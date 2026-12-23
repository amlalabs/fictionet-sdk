import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPullOrdinary

/-! # Every datagram that left in a run of pulls has exactly one acceptance number -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}
local notation "rowsOf" => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `id` is the acceptance of the datagram `d`, the `k`-th that left row `slot` of `rows`. The
two cases are a source datagram and an ordinary one. -/
structure PublicUdpPullLeftOrdinal (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (c₀ : Cfg) (q : RunWithConfig)
    (tagged : List (Usize × Udp.Host.PendingSend)) (history : PublicSourceHistory)
    (ledger : List PublicUdpOrdinalEntry) (slot : Usize) (k : Nat) (d : PublicSourcePullLeft) (id : Nat) : Prop where
  location : d.slot = slot
  accepted : ∃ (entry : PublicUdpOrdinalEntry) (sock : Socket U P) (es : List Meta) (met : Slice Meta)
      (pay : Slice U8) (m : Meta),
    ledger[id]? = some entry ∧ (rowsOf mem).row rows slot = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    es[k]? = some m ∧ d.destination = m.remote ∧
    ((∃ (src : PublicSourceEntry), entry.sourceEntry = some src ∧ d.occ = some src.occ ∧
      src.slot = slot ∧ src.pos = k ∧ src.Match pay.val m) ∨
    (∃ (packet : Udp.Host.PendingSend), d.occ = none ∧ entry.ordinaryAt slot = some packet ∧
      (pendingAtRow slot tagged)[(publicOrdinaryFrom history.entries slot 0 (es.take k)).length]? = some packet ∧
      RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet ∧
      ((ledger.take id).filterMap (PublicUdpOrdinalEntry.ordinaryAt slot)).length =
        (publicOrdinaryFrom history.entries slot 0 (es.take k)).length))

/-- Every datagram that left was accepted once: its number, its octets, its row and its index. -/
theorem PublicSourcePullTotals.left_ordinal
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k : Nat} {d : PublicSourcePullLeft} (left : (publicSourceLeftAt lefts slot)[k]? = some d) :
    ∃ id, PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger slot k d id := by
  cases occ : d.occ with
  | none =>
    obtain ⟨sock, es, met, pay, m, _, row, view, loc, atMeta, goes, packet, id, entry, read, bytes, accepted,
      plain, count⟩ := totals.ordinary_left_on_rows state aligned left occ
    exact ⟨id, loc, entry, sock, es, met, pay, m, accepted, row, view, atMeta, goes,
      .inr ⟨packet, occ, plain, read, bytes, count⟩⟩
  | some source =>
    obtain ⟨loc, fromHistory⟩ := totals.left_original_position left
    obtain ⟨src, member, rfl, rfl, srcOcc⟩ := publicSourceOccAt_some (fromHistory.symm.trans occ)
    obtain ⟨id, entry, before, tracked, _⟩ := aligned.queued_source_id state.body.ordered member
    obtain ⟨inside, sock, row⟩ := state.body.present src member
    obtain ⟨es, met, pay, tx⟩ := (state.body.fifo src.slot sock inside row).tx
    obtain ⟨m, atSource, bytes⟩ := tx.tracked src member rfl
    obtain ⟨m', atMeta, goes⟩ := totals.took_at row tx.view left
    obtain rfl := Option.some.inj (atSource.symm.trans atMeta)
    exact ⟨id, loc, entry, sock, es, met, pay, m, before, row, tx.view, atSource, goes,
      .inl ⟨src, tracked, occ.trans (congrArg some srcOcc.symm), rfl, rfl, bytes⟩⟩

private theorem acceptance_not_source_and_ordinary {entry : PublicUdpOrdinalEntry}
    {src : PublicSourceEntry} {slot : Usize} {pkt : Udp.Host.PendingSend}
    (source : entry.sourceEntry = some src) (ordinary : entry.ordinaryAt slot = some pkt) : False := by
  cases h : entry.queued with
  | none => simp [PublicUdpOrdinalEntry.sourceEntry, h] at source
  | some position =>
    cases position with
    | source =>
      simp [PublicUdpOrdinalEntry.ordinaryAt, PublicUdpOrdinalEntry.ordinaryEntry,
        PublicUdpOrdinalPosition.ordinaryEntry, h] at ordinary
    | ordinary | bootstrap =>
      simp [PublicUdpOrdinalEntry.sourceEntry, PublicUdpOrdinalPosition.sourceEntry, h] at source

/-- Two datagrams that left with one acceptance number are one: the same row and index. -/
theorem PublicSourcePullTotals.left_ordinal_injective
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {a b : Usize} {i j id : Nat} {da db : PublicSourcePullLeft}
    (leftA : (publicSourceLeftAt lefts a)[i]? = some da) (leftB : (publicSourceLeftAt lefts b)[j]? = some db)
    (first : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger a i da id)
    (second : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger b j db id) :
    a = b ∧ i = j ∧ da = db := by
  obtain ⟨ea, _, _, _, _, _, idA, arow, aview, atA, _, classA⟩ := first.accepted
  obtain ⟨eb, _, _, _, _, _, idB, brow, bview, atB, _, classB⟩ := second.accepted
  obtain rfl := Option.some.inj (idA.symm.trans idB)
  rcases classA with ⟨srcA, srcReadA, _, slotA, posA, _⟩ | ⟨_, daPlain, packetA, _, _, countA⟩
  · rcases classB with ⟨srcB, srcReadB, _, slotB, posB, _⟩ | ⟨_, _, packetB, _, _, _⟩
    · obtain rfl := Option.some.inj (srcReadA.symm.trans srcReadB)
      obtain rfl := slotA.symm.trans slotB
      obtain rfl := posA.symm.trans posB
      exact ⟨rfl, rfl, Option.some.inj (leftA.symm.trans leftB)⟩
    · exact (acceptance_not_source_and_ordinary srcReadA packetB).elim
  · rcases classB with ⟨_, srcReadB, _⟩ | ⟨_, dbPlain, packetB, _, _, countB⟩
    · exact (acceptance_not_source_and_ordinary srcReadB packetA).elim
    · exact totals.ordinary_left_ordinal_unique arow brow aview bview leftA leftB daPlain dbPlain
        atA atB idA idB packetA packetB countA countB

/-- A datagram that left has one acceptance number. -/
theorem PublicSourcePullTotals.left_ordinal_functional
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {slot : Usize} {k a b : Nat} {d : PublicSourcePullLeft} (left : (publicSourceLeftAt lefts slot)[k]? = some d)
    (first : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger slot k d a)
    (second : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger slot k d b) : a = b := by
  obtain ⟨ea, _, _, _, _, _, idA, rowA, viewA, _, _, classA⟩ := first.accepted
  obtain ⟨eb, _, _, _, _, _, idB, rowB, viewB, _, _, classB⟩ := second.accepted
  rcases classA with ⟨srcA, srcReadA, kindA, slotA, rankA, _⟩ | ⟨_, plainA, packetA, _, _, countA⟩
  · rcases classB with ⟨srcB, srcReadB, _, slotB, rankB, _⟩ | ⟨_, plainB, _⟩
    · exact aligned.queued_source_id_unique state.body.ordered idA idB srcReadA srcReadB
        (slotA.trans slotB.symm) (rankA.trans rankB.symm)
    · cases kindA.symm.trans plainB
  · rcases classB with ⟨_, _, kindB, _⟩ | ⟨_, _, packetB, _, _, countB⟩
    · cases kindB.symm.trans plainA
    · obtain rfl := Option.some.inj (Library.ok_inj (rowA.symm.trans rowB))
      obtain ⟨rfl, rfl, rfl⟩ := view_det viewA viewB
      obtain ⟨_, ⟨_, _, _, _, _, count, inside, _⟩, _⟩ := totals.took slot k d left
      obtain rfl := Library.ok_inj (count.symm.trans state.body.count)
      obtain ⟨_, _, _, _, _, id, _, _, _, _, _, _, unique⟩ := totals.ordinary_left_ordinal state aligned
        inside rowA viewA left plainA
      exact (unique a ea idA (by simp [packetA]) countA).symm.trans (unique b eb idB (by simp [packetB]) countB)

#print axioms PublicSourcePullTotals.left_ordinal
#print axioms PublicSourcePullTotals.left_ordinal_injective
#print axioms PublicSourcePullTotals.left_ordinal_functional

end StackGlue.Poll
