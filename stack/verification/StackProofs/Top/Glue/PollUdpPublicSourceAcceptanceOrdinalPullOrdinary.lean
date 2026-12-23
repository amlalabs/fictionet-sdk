import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPull
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalOrdinaryDistinct

/-! # The acceptance number of an ordinary datagram that left in a run of pulls -/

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

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}
local notation "rowsOf" => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The ordinary datagram that left a row as its `k`-th is this one acceptance, also when two
accepted datagrams have the same octets. -/
theorem PublicSourcePullTotals.ordinary_left_ordinal
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {sock : Socket U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    {k : Nat} {d : PublicSourcePullLeft}
    (inside : slot.val < n.val) (row : (rowsOf mem).row u.rows slot = ok (some sock))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (left : (publicSourceLeftAt lefts slot)[k]? = some d) (ordinary : d.occ = none) :
    let rank := (publicOrdinaryFrom history.entries slot 0 (es.take k)).length
    d.slot = slot ∧ ∃ m, es[k]? = some m ∧ d.destination = m.remote ∧
    ∃ (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
      (pendingAtRow slot tagged)[rank]? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
      ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
      ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length = rank ∧
      ∀ (j : Nat) (other : PublicUdpOrdinalEntry), ledger[j]? = some other →
        (other.ordinaryAt slot).isSome = true →
        ((ledger.take j).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length = rank → id = j := by
  obtain ⟨sameSlot, classification⟩ := totals.left_original_position left
  have origin : publicSourceAt history.entries slot k = false := by
    rw [← publicSourceOccAt_isSome, ← classification, ordinary]
    rfl
  obtain ⟨m, atMeta, goes⟩ := totals.took_at row view left
  obtain ⟨packet, id, entry, read, retained, accepted, packetAt, count⟩ :=
    publicSource_ordinary_rank_ordinal state aligned inside row view atMeta origin
  exact ⟨sameSlot, m, atMeta, goes, packet, id, entry, read, retained, accepted, packetAt, count,
    fun j other accepted' ordinary' count' => filterMap_rank_unique _ accepted accepted'
      (by simp [packetAt]) ordinary' (count.trans count'.symm)⟩

/-- The same, with the row it left read from the state before the pulls. -/
theorem PublicSourcePullTotals.ordinary_left_on_rows
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k : Nat} {d : PublicSourcePullLeft}
    (left : (publicSourceLeftAt lefts slot)[k]? = some d) (ordinary : d.occ = none) :
    ∃ (sock : Socket U P) (es : List Meta) (met : Slice Meta) (pay : Slice U8) (m : Meta),
      slot.val < n.val ∧ (rowsOf mem).row u.rows slot = ok (some sock) ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
      d.slot = slot ∧ es[k]? = some m ∧ d.destination = m.remote ∧
      ∃ (packet : Udp.Host.PendingSend) (id : Nat) (entry : PublicUdpOrdinalEntry),
        (pendingAtRow slot tagged)[(publicOrdinaryFrom history.entries slot 0 (es.take k)).length]? = some packet ∧
        RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
        ledger[id]? = some entry ∧ entry.ordinaryAt slot = some packet ∧
        ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length =
          (publicOrdinaryFrom history.entries slot 0 (es.take k)).length := by
  obtain ⟨_, ⟨_, sock, es, met, pay, count, inside, row, view, _⟩, _⟩ := totals.took slot k d left
  obtain rfl := Library.ok_inj (count.symm.trans state.body.count)
  obtain ⟨loc, m, atMeta, goes, packet, id, entry, read, retained, fromLedger, ordinaryEntry, prior, _⟩ :=
    totals.ordinary_left_ordinal state aligned inside row view left ordinary
  exact ⟨sock, es, met, pay, m, inside, row, view, loc, atMeta, goes,
    packet, id, entry, read, retained, fromLedger, ordinaryEntry, prior⟩

/-- Two ordinary datagrams that left at different places never share an acceptance number. -/
theorem PublicSourcePullTotals.ordinary_left_ordinal_unique
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {a b : Usize} {asock bsock : Socket U P} {aes bes : List Meta}
    {amet bmet : Slice Meta} {apay bpay : Slice U8} {i j id : Nat} {da db : PublicSourcePullLeft} {ma mb : Meta}
    {ea eb : PublicUdpOrdinalEntry} {pa pb : Udp.Host.PendingSend}
    (arow : (rowsOf mem).row u.rows a = ok (some asock)) (brow : (rowsOf mem).row u.rows b = ok (some bsock))
    (aview : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      asock.tx aes amet apay)
    (bview : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      bsock.tx bes bmet bpay)
    (leftA : (publicSourceLeftAt lefts a)[i]? = some da) (leftB : (publicSourceLeftAt lefts b)[j]? = some db)
    (plainA : da.occ = none) (plainB : db.occ = none) (atA : aes[i]? = some ma) (atB : bes[j]? = some mb)
    (idA : ledger[id]? = some ea) (idB : ledger[id]? = some eb)
    (packetA : ea.ordinaryAt a = some pa) (packetB : eb.ordinaryAt b = some pb)
    (countA : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt a)).length =
      (publicOrdinaryFrom history.entries a 0 (aes.take i)).length)
    (countB : ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt b)).length =
      (publicOrdinaryFrom history.entries b 0 (bes.take j)).length) :
    a = b ∧ i = j ∧ da = db := by
  have ordinaryA : publicSourceAt history.entries a i = false := by
    rw [← publicSourceOccAt_isSome, ← totals.order a i da leftA, plainA]
    rfl
  have ordinaryB : publicSourceAt history.entries b j = false := by
    rw [← publicSourceOccAt_isSome, ← totals.order b j db leftB, plainB]
    rfl
  obtain ⟨rfl, rfl⟩ := publicOrdinary_native_rank_unique (mem := mem)
    arow brow aview bview atA atB ordinaryA ordinaryB idA idB packetA packetB countA countB
  exact ⟨rfl, rfl, Option.some.inj (leftA.symm.trans leftB)⟩

#print axioms PublicSourcePullTotals.ordinary_left_ordinal
#print axioms PublicSourcePullTotals.ordinary_left_on_rows
#print axioms PublicSourcePullTotals.ordinary_left_ordinal_unique

end StackGlue.Poll
