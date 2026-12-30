import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Top.Calls.QuietUnput
import TcpLayer.Top.Wake.FarEnd
import TcpLayer.Top.Wake.FirstReset

/-! # Resets owed after an empty quiet point: definitions, initialization and first reply

`OwedFromPutOff mem t P mid s`: the clock of `s` is at most `t` (below `FAR`), every open connected
row in `s` either carries `P` on its network endpoints or is quiet up to `t` (`QuietUnput`), every
reset owed on a closed row carries `P`, and every live entry in the host's owed ring carries `P`.

`OwedFromPutOff.of_empty_rests` establishes it on a resting host with an empty owed ring, and
`OwedFromPutOff.first_reply` reads `P` off the first reset on the TCP record. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerStepClock TcpLayerAcceptance
open TcpLayerTopQuietUnput
open TcpLayerNoHangs (FirstOwed OwedNth owedNth_iff)
open TcpLayerTopTimersQuiet (FullRing)
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {mid s next : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

/-- What stands at place `k` of the queue: the reply that stood there at `mid`, or one behind all of those,
which carries `P`. -/
def StandsSince (mem : memory.Memory M Bf Rn Rw Ow) (P : fictionet_proto_tcp.segment.Network → U8 → Prop)
    (mid : Tcp M Bf Rn Rw Ow) (k : Nat) (item : Owed) : Prop :=
  if k < mid.owed_len.val then OwedNth mem mid k item else P item.ends.network (item.tos &&& 252#u8)

/-- The queue of `len` replies from place `start` of `owed` lies in its storage and begins with the replies
that `mid` owed, every reply behind them carries `P`, and one is put off (`mask`) only while there is one. -/
structure QueueFrom (mem : memory.Memory M Bf Rn Rw Ow) (P : fictionet_proto_tcp.segment.Network → U8 → Prop)
    (mid : Tcp M Bf Rn Rw Ow) (owed : Ow) (start len : Usize) (mask : U8) : Prop where
  inside : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref owed = ok view →
    start.val < view.val.length ∧ len.val ≤ view.val.length
  /-- The storage is as large as it was. -/
  size : ∀ view old, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref owed = ok view →
    mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref mid.owed = ok old → view.length = old.length
  longer : mid.owed_len.val ≤ len.val
  items : ∀ view, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref owed = ok view →
    ∀ k, k < len.val → ∀ item, view.val[(start.val + k) % view.val.length]? = some item →
      StandsSince mem P mid k item
  waiting : mask &&& DEFERRED_OWED ≠ 0#u8 → 0 < len.val

/-- `QueueFrom` of the queue of `s`. -/
abbrev RingFrom (mem : memory.Memory M Bf Rn Rw Ow) (P : fictionet_proto_tcp.segment.Network → U8 → Prop)
    (mid s : Tcp M Bf Rn Rw Ow) : Prop :=
  QueueFrom mem P mid s.owed s.owed_start s.owed_len s.deferred_mask

/-- None is put off now. -/
theorem QueueFrom.cleared {owed : Ow} {start len : Usize} {mask : U8}
    (queue : QueueFrom mem P mid owed start len mask) : QueueFrom mem P mid owed start len 0#u8 :=
  { queue with waiting := fun set_ => absurd (UScalar.eq_of_val_eq (by rw [UScalar.val_and]; simp)) set_ }

/-- What `s` owes after the quiet point `mid`: every open connected row not carrying `P` on its endpoints and
masked type of service octet is quiet up to `t`; the queue begins with the replies that `mid` owed, and every
reset owed behind them or on a row carries `P`. A row may keep a reset of another path only while the queue of
`mid` was full. -/
structure OwedFromPutOff (mem : memory.Memory M Bf Rn Rw Ow) (t : Nat)
    (P : fictionet_proto_tcp.segment.Network → U8 → Prop) (mid s : Tcp M Bf Rn Rw Ow) : Prop where
  early : t < U64.max - 1
  clock : s.clock.val ≤ t
  counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  openRows : ∀ i row, SlotSome mem s i row → HasFourTuple row.incarnation.state →
    P row.incarnation.ends.network (rowTos row) ∨ QuietUnput mem t ⟨i, row.generation⟩ s
  rowResets : ∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem s i row →
    row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8) ∨ FullRing mem mid
  ring : RingFrom mem P mid s

theorem OwedFromPutOff.far (kept : OwedFromPutOff mem t P mid s) : t < seq.FAR.val := by
  have := kept.early
  rw [seq.FAR_val_max]
  omega

theorem OwedFromPutOff.owed_ring (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s) :
    OwedRing (owedLaw laws) s :=
  let ⟨start_lt, len_le⟩ := kept.ring.inside _ ((owedLaw laws).as_ref s.owed)
  ⟨start_lt, len_le⟩

/-- Every open connected row not carrying `P` on its endpoints and masked type of service octet is
not the prepared row of `s`, and a prepared reply is one the queue holds. -/
structure NotPreparedFrom (mem : memory.Memory M Bf Rn Rw Ow)
    (P : fictionet_proto_tcp.segment.Network → U8 → Prop) (s : Tcp M Bf Rn Rw Ow) : Prop where
  rows : ∀ i row, SlotSome mem s i row → HasFourTuple row.incarnation.state →
    P row.incarnation.ends.network (rowTos row) ∨ NotPreparedFor mem ⟨i, row.generation⟩ s
  reply : s.prepared = .Reset → (TcpEffect.chosenOwed s).val < s.owed_len.val

theorem OwedFromPutOff.at_mtu {mtu : U32} :
    OwedFromPutOff mem t P mid { s with device_mtu := mtu } ↔ OwedFromPutOff mem t P mid s := by
  constructor <;> intro h <;> exact ⟨h.early, h.clock, h.counted, h.openRows, h.rowResets, h.ring⟩

/-- The device's MTU at the quiet point is not read. -/
theorem OwedFromPutOff.since_mtu {mtu : U32} :
    OwedFromPutOff mem t P { mid with device_mtu := mtu } s ↔ OwedFromPutOff mem t P mid s := by
  constructor <;> intro h <;> exact ⟨h.early, h.clock, h.counted, h.openRows, h.rowResets,
    ⟨h.ring.inside, h.ring.size, h.ring.longer, h.ring.items, h.ring.waiting⟩⟩

/-- A host resting at `t` satisfies `OwedFromPutOff` since itself for any predicate `P`
implied by `PutOffOnly` together with `PutOffOnly.far_end`. -/
theorem OwedFromPutOff.of_rests
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    (rests : RestsAt mem s t) (clock : s.clock.val ≤ t)
    (early : t < U64.max - 1)
    {Q : Option Owed → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (all : PutOffOnly mem s.clock.val Q s)
    (imp : ∀ net tos, Q none net tos →
      ((∃ id, ∃ x ∈ subLog id (toHostLog (project l)), ∃ port w t' here b route,
          w.address = TcpLayerTop.remoteAddrOf net ∧ x.opens = some (.active port w) ∧
          x.ev = .entry (.user t' (.openActive here b route))) ∨
        ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
          tcpDgSource datagram.endpoints = TcpLayerTop.remoteAddrOf net ∧
          unspecifiedSource (TcpLayerTop.remoteAddrOf net) = false) →
      P net tos) :
    OwedFromPutOff mem t P s s where
  early := early
  clock := clock
  counted := all.counted
  openRows i row slot paired := by
    by_cases put : PutOff mem s (slotRecordId i row)
    · left
      obtain ⟨at_, i', row', slot', is, -, marked⟩ := id put
      have hNm : (⟨i', row'.generation⟩ : TcpName) = ⟨i, row.generation⟩ := tcpNameId_inj is
      have hi : i' = i := congrArg (·.row) hNm
      rw [hi] at slot'
      have hSameRow : row' = row :=
        Option.some.inj (Library.ok_inj (slot'.choose_spec.2.2.symm.trans slot.choose_spec.2.2))
      rw [hSameRow] at marked
      obtain ⟨_, base, -⟩ := rel.2
      obtain ⟨_, own, rows, -⟩ := base.witness
      obtain ⟨-, holds⟩ := all.row base.toRel at_ slot.choose_spec.2.2 marked
      have open_ : row.incarnation.state ≠ .Closed := fun closed => by rw [closed] at paired; exact paired
      obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
      have named := active.in_names
      have hNow := TcpLayerTopRecoverable.current_of_recReads_last (own.1 _ named) active.latest
      have hFar := PutOffOnly.far_end all rel put own hNow
      have hPair : inc.pair = endsToPair row.ends :=
        pair_of_tcbs (tcbsOf_row rel slot paired own active.latest)
      have hRem : inc.pair.remoteSocket.address = TcpLayerTop.remoteAddrOf row.ends.network := by
        rw [hPair]; rcases row.ends with ⟨_ | _⟩ <;> rfl
      refine imp row.ends.network (rowTos row) holds ?_
      rcases hFar with ⟨x, hx, port, t', here, b, route, hOpens, hEv⟩ | ⟨num, dg, hIn, hSrc, hSpec⟩
      · exact .inl ⟨slotRecordId i row, x, hx, port, inc.pair.remoteSocket, t', here, b, route, hRem, hOpens, hEv⟩
      · exact .inr ⟨num, dg, hIn, hSrc.trans hRem, hRem ▸ hSpec⟩
    · exact .inr (QuietUnput.of_rests rel rests clock put)
  rowResets i row ends seqNo tos hop tsP tsV tsE slot hReset := by
    obtain ⟨_, base, -⟩ := rel.2
    obtain ⟨_, _, _, _, due⟩ := base.witness
    rcases (rests.rows i row slot).1 with idle | ⟨-, -, full⟩
    · have hOwes := due.pending_reset_tracked i row slot (by rw [hReset]; nofun)
      rw [hOwes] at idle; cases idle
    · exact .inr full
  ring := by
    obtain ⟨_, base, -⟩ := rel.2
    refine ⟨fun view hView => ?_, fun _ _ now_ then_ => congrArg _ (Library.ok_inj (now_.symm.trans then_)), le_rfl,
      fun view hView k hk item at_ => (ite_eq_left hk).mpr ⟨view, hView, at_⟩,
      fun set_ => (base.toRel.host_queue.deferred_owed_imp set_).1⟩
    obtain rfl := Library.ok_inj (hView.symm.trans ((owedLaw laws).as_ref s.owed))
    exact ⟨base.toRel.clock_inv.owed_ring.start_lt, base.toRel.clock_inv.owed_ring.len_le⟩

private theorem goesOver_of_owedItem {o : Owed} {entry : QueuedReply} (m : OwedItemMatches o entry) :
    GoesOver o.ends.network (o.tos &&& 252#u8) entry := by
  cases entry with
  | reply =>
    refine ⟨m.destination, m.source, ?_⟩
    rw [m.zero_tos]
    exact UScalar.eq_of_val_eq (by rw [UScalar.val_and]; rfl)
  | conn src dst tx more =>
    refine ⟨m.source, m.destination, ?_⟩
    rw [← m.diffserv, ← TcpLayerTopHandshakeStatusSet.tos_mask_div4]
    exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero
      (TcpLayerTopHandshakeSynRecvArmRstItem.tos_mask_mod4 _))).symm

/-- Where nothing was owed at the quiet point, the first reset on the TCP record carries `P` on its
network endpoints and masked type of service octet. -/
theorem OwedFromPutOff.first_reply (kept : OwedFromPutOff mem t P mid s)
    (empty : mid.owed_len.val = 0)
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {st : OwedState} (state : owedState (project l) = some st)
    {q : QueuedReply} {rest : List QueuedReply}
    (first : st.replies ++ st.aborts.map Prod.snd = q :: rest) :
    ∃ network tos, GoesOver network tos q ∧ P network tos := by
  obtain ⟨-, _, inv, -⟩ := id rel
  obtain ⟨_, same, length, places, -, aborts, -⟩ := inv.toRel.host_queue.owed_match
  obtain rfl := Option.some.inj (state.symm.trans same)
  cases hRep : st.replies with
  | cons r tail =>
    rw [hRep] at first
    obtain rfl := (List.cons.inj first).1
    have hPos : 0 < s.owed_len.val := by rw [← length, hRep]; simp
    obtain ⟨item, _, there, head, matches_⟩ := places 0 hPos
    rw [hRep] at head
    obtain rfl := Option.some.inj head
    have hP := (ite_eq_right (by omega)).mp (kept.ring.items _ ((owedLaw laws).as_ref s.owed) 0 hPos item there)
    exact ⟨item.ends.network, item.tos &&& 252#u8, goesOver_of_owedItem matches_, hP⟩
  | nil =>
    rw [hRep, List.nil_append] at first
    cases hAb : st.aborts with
    | nil => rw [hAb] at first; cases first
    | cons p tail =>
      rw [hAb, List.map_cons] at first
      obtain rfl := (List.cons.inj first).1
      obtain ⟨i, row, ends, seqNo, tos, hop, tsP, tsV, tsE, slot, -, hReset, matches_⟩ :=
        aborts p.1 p.2 (by rw [hAb]; exact List.mem_cons_self)
      have hP := (kept.rowResets i row ends seqNo tos hop tsP tsV tsE slot hReset).resolve_right
        fun ⟨old, read, full⟩ => by
          have := (kept.ring.inside _ ((owedLaw laws).as_ref s.owed)).1
          have : ((owedLaw laws).view s.owed).val.length = old.val.length := kept.ring.size _ _ ((owedLaw laws).as_ref s.owed) read
          have : old.val.length ≤ mid.owed_len.val := full
          omega
      exact ⟨ends.network, tos &&& 252#u8, goesOver_of_owedItem matches_, hP⟩

end TcpTop

namespace TcpLayerTopEmptyOwed

open TcpTop (OwedFromPutOff NotPreparedFrom QuietUnput NotPreparedFor RingFrom SameRowEnds rowTos)

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {mid s next : Tcp M Bf Rn Rw Ow} {t : Nat} {P : fictionet_proto_tcp.segment.Network → U8 → Prop}

theorem tos_mask_idem (v : U8) : (v &&& 252#u8) &&& 252#u8 = v &&& 252#u8 :=
  UScalar.eq_of_val_eq (by rw [UScalar.val_and, UScalar.val_and, Nat.land_assoc]; rfl)

theorem dummy_quiet (clock : s.clock.val ≤ t) :
    ∃ nm : TcpName, QuietUnput mem t nm s ∧ NotPreparedFor mem nm s := by
  by_cases h0 : ∃ row, SlotSome mem s 0#usize row
  · obtain ⟨row, slot⟩ := h0
    let g : U64 := if row.generation = 0#u64 then 1#u64 else 0#u64
    have hne : row.generation ≠ g := by
      dsimp only [g]; split
      · rename_i hEq; rw [hEq]; decide
      · rename_i hNe; exact hNe
    have absent : ∀ r, SlotSome mem s 0#usize r → r.generation ≠ g := fun r sr hg => by
      have eq := Option.some.inj (Library.ok_inj (sr.choose_spec.2.2.symm.trans slot.choose_spec.2.2))
      exact hne (eq ▸ hg)
    exact ⟨⟨0#usize, g⟩, ⟨clock, fun r sr hg _ => absurd hg (absent r sr)⟩,
      fun r sr hg _ => absurd hg (absent r sr)⟩
  · exact ⟨⟨0#usize, 0#u64⟩, ⟨clock, fun r sr _ _ => absurd ⟨r, sr⟩ h0⟩,
      fun r sr _ _ => absurd ⟨r, sr⟩ h0⟩

theorem openRows_step (kept : OwedFromPutOff mem t P mid s)
    (same : ∀ nm, SameRowEnds mem nm s next)
    (quiet : ∀ nm, QuietUnput mem t nm s → QuietUnput mem t nm next) :
    ∀ i row, SlotSome mem next i row → HasFourTuple row.incarnation.state →
      P row.incarnation.ends.network (rowTos row) ∨ QuietUnput mem t ⟨i, row.generation⟩ next := by
  intro i row slot paired
  obtain ⟨old, prior, gen, paired0, endsEq, tosEq⟩ := same ⟨i, row.generation⟩ row slot rfl paired
  rcases kept.openRows i old prior paired0 with hP | hQ
  · exact .inl (endsEq ▸ tosEq ▸ hP)
  · dsimp only at gen; rw [← gen]; exact .inr (quiet ⟨i, old.generation⟩ hQ)

theorem openRows_step_notPrep (kept : OwedFromPutOff mem t P mid s)
    (notPrep : NotPreparedFrom mem P s)
    (same : ∀ nm, SameRowEnds mem nm s next)
    (quiet : ∀ nm, QuietUnput mem t nm s → NotPreparedFor mem nm s → QuietUnput mem t nm next) :
    ∀ i row, SlotSome mem next i row → HasFourTuple row.incarnation.state →
      P row.incarnation.ends.network (rowTos row) ∨ QuietUnput mem t ⟨i, row.generation⟩ next := by
  intro i row slot paired
  obtain ⟨old, prior, gen, paired0, endsEq, tosEq⟩ := same ⟨i, row.generation⟩ row slot rfl paired
  rcases kept.openRows i old prior paired0 with hP | hQ
  · exact .inl (endsEq ▸ tosEq ▸ hP)
  · rcases notPrep.rows i old prior paired0 with hP | hNP
    · exact .inl (endsEq ▸ tosEq ▸ hP)
    · dsimp only at gen; rw [← gen]; exact .inr (quiet ⟨i, old.generation⟩ hQ hNP)

theorem rowResets_of_rowsRel (kept : OwedFromPutOff mem t P mid s)
    {R : Usize → conn.Conn Bf Rn → conn.Conn Bf Rn → Prop}
    (rel : RowsRel mem R s next)
    (keep : ∀ i old row, R i old row → row.reset = old.reset ∨ row.reset = .None) :
    ∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
      row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8) ∨ FullRing mem mid := by
  intro i row ends seqNo tos hop tsP tsV tsE slot hReset
  obtain ⟨old, prior, hR⟩ := rel.back i row slot
  rcases keep i old row hR with hSame | hNone
  · exact kept.rowResets i old ends seqNo tos hop tsP tsV tsE prior (hSame.symm.trans hReset)
  · rw [hNone] at hReset; cases hReset

theorem rowResets_of_same_rows (kept : OwedFromPutOff mem t P mid s)
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (sameRow : ∀ i, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row next.rows i =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i) :
    ∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
      row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8) ∨ FullRing mem mid := by
  intro i row ends seqNo tos hop tsP tsV tsE ⟨n, counted, inside, read⟩ hReset
  exact kept.rowResets i row ends seqNo tos hop tsP tsV tsE
    ⟨n, sameCount.symm.trans counted, inside, (sameRow i).symm.trans read⟩ hReset

theorem rowResets_of_write_slot (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {at_ : Usize} {old replacement : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (hRows : next.rows = back (some replacement))
    (hKeep : replacement.reset = old.reset ∨ replacement.reset = .None) :
    ∀ i row ends seqNo tos hop tsP tsV tsE, SlotSome mem next i row →
      row.reset = .Owed ends seqNo tos hop tsP tsV tsE → P ends.network (tos &&& 252#u8) ∨ FullRing mem mid := by
  intro i row ends seqNo tos hop tsP tsV tsE slot hReset
  obtain ⟨others, here, -⟩ := slot_write laws hMut hRows
  by_cases chosen : i = at_
  · subst chosen
    obtain ⟨rfl, hOld⟩ := here row slot
    rcases hKeep with hSame | hNone
    · exact kept.rowResets i old ends seqNo tos hop tsP tsV tsE hOld (hSame.symm.trans hReset)
    · rw [hNone] at hReset; cases hReset
  · exact kept.rowResets i row ends seqNo tos hop tsP tsV tsE ((others i row chosen).mp slot) hReset

theorem counted_of_sameCount (kept : OwedFromPutOff mem t P mid s)
    (sameCount : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) :
    ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count next.rows = ok n :=
  ⟨kept.counted.choose, sameCount.trans kept.counted.choose_spec⟩

theorem kept_of_stepped (kept : OwedFromPutOff mem t P mid s) {now : U64}
    (by_ : callTime now ≤ t) : OwedFromPutOff mem t P mid (stepped s now) := by
  have hEffLe : (effNow s now).val ≤ t := by rw [effNow_val]; exact Nat.max_le.mpr ⟨by_, kept.clock⟩
  rw [stepped_eq]
  refine ⟨kept.early, hEffLe, kept.counted, fun i row slot paired => ?_, kept.rowResets, kept.ring⟩
  rcases kept.openRows i row slot paired with hP | hQ
  · exact .inl hP
  · exact .inr ⟨hEffLe, hQ.2⟩

theorem kept_of_none_mut (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {at_ : Usize} {back : Option (conn.Conn Bf Rn) → Rw}
    (hMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back))
    (hClock : next.clock = s.clock) (hRows : next.rows = back none)
    (ring : RingFrom mem P mid next) : OwedFromPutOff mem t P mid next := by
  have hSame : next.rows = s.rows := hRows.trans (laws.rows.2.2.2 _ _ _ hMut)
  refine ⟨kept.early, hClock ▸ kept.clock, counted_of_sameCount kept (congrArg _ hSame), fun i row sr paired => ?_,
    rowResets_of_same_rows kept (congrArg _ hSame) (fun i => congrArg (fun r =>
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r i) hSame),
    ring⟩
  have sr0 : SlotSome mem s i row :=
    ⟨sr.choose, (congrArg _ hSame).symm.trans sr.choose_spec.1, sr.choose_spec.2.1,
      (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r i)
        hSame).symm.trans sr.choose_spec.2.2⟩
  rcases kept.openRows i row sr0 paired with hP | hQ
  · exact .inl hP
  · exact .inr (quiet_of_same_slot hQ (hClock ▸ kept.clock) (congrArg _ hSame)
      (congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r i) hSame))

theorem kept_of_same_mut (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {at_ : Usize} {row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (hMut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (hClock : next.clock = s.clock) (hRows : next.rows = back (some row))
    (ring : RingFrom mem P mid next) : OwedFromPutOff mem t P mid next := by
  obtain ⟨sameCount, reads⟩ := laws.rows.2.1 s.rows at_ row back hMut row
  obtain ⟨others, here, -⟩ := slot_write laws hMut hRows
  refine ⟨kept.early, hClock ▸ kept.clock, counted_of_sameCount kept ((congrArg _ hRows).trans sameCount),
    fun i found sr paired => ?_,
    rowResets_of_write_slot laws kept hMut hRows (.inl rfl),
    ring⟩
  by_cases chosen : i = at_
  · subst chosen
    obtain ⟨rfl, hOldSlot⟩ := here found sr
    rcases kept.openRows i found hOldSlot paired with hP | hQ
    · exact .inl hP
    · exact .inr ⟨hClock ▸ kept.clock, fun r sr' hg ho => by obtain ⟨rfl, _⟩ := here r sr'; exact hQ.2 r hOldSlot hg ho⟩
  · have hOldSlot := (others i found chosen).mp sr
    rcases kept.openRows i found hOldSlot paired with hP | hQ
    · exact .inl hP
    · exact .inr (quiet_of_same_slot hQ (hClock ▸ kept.clock) ((congrArg _ hRows).trans sameCount)
        ((congrArg (fun r => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row r i) hRows).trans
          ((reads i).trans (ite_eq_right chosen))))

theorem take_owed_ring (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    (past : mid.owed_len.val ≤ (TcpEffect.chosenOwed s).val)
    (below : (TcpEffect.chosenOwed s).val < s.owed_len.val) {owed : Owed}
    (run : Tcp.take_owed mem s = ok (owed, next)) : RingFrom mem P mid next := by
  have ring := kept.owed_ring laws
  obtain ⟨_, chosen⟩ := ring.some (TcpEffect.chosenOwed s).val
  obtain ⟨_, _, _, takes, taken⟩ := TcpEffect.Tcp.take_owed_spec ring below chosen
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj (run.symm.trans takes)
  have fewer := taken.fewer
  refine ⟨fun view read => ?_, fun view old read then_ => ?_, by dsimp only; omega, fun view read k lt item at_ => ?_,
    fun set_ => ?_⟩
  · obtain rfl := Library.ok_inj (read.symm.trans ((owedLaw laws).as_ref _))
    exact ⟨(taken.ring ring).start_lt, (taken.ring ring).len_le⟩
  · obtain rfl := Library.ok_inj (read.symm.trans ((owedLaw laws).as_ref _))
    exact taken.size.trans (kept.ring.size _ _ ((owedLaw laws).as_ref s.owed) then_)
  · obtain rfl := Library.ok_inj (read.symm.trans ((owedLaw laws).as_ref _))
    dsimp only at lt
    have stood := kept.ring.items _ ((owedLaw laws).as_ref s.owed) _ (by split <;> omega) item
      ((taken.others k lt).symm.trans at_)
    split at stood
    · exact stood
    · exact (ite_eq_right (by omega)).mpr ((ite_eq_right (by omega)).mp stood)
  · have := TcpEffect.chosenOwed_pos (s := s) set_
    dsimp only
    omega

theorem queue_owed_ring (laws : TcpStorageLaws mem) (kept : OwedFromPutOff mem t P mid s)
    {owed : Owed} {b : Bool} (hP : P owed.ends.network (owed.tos &&& 252#u8) ∨ FullRing mem mid)
    (run : TcpEffect.QueueOwedRun mem s owed (b, next)) : RingFrom mem P mid next := by
  obtain ⟨places0, back0, hRef0, hMut0, hBack0⟩ := laws.owed s.owed
  cases run with
  | @full places back asMut _ =>
    have ⟨hPl, hBk⟩ := Library.ok_pair_inj (hMut0.symm.trans asMut)
    rw [hPl] at hRef0 hBack0
    rw [hBk] at hBack0
    have hBackRef := hBack0 places rfl
    refine ⟨fun view hView => ?_, fun view old hView then_ => ?_, kept.ring.longer, fun view hView k hk item hAt => ?_,
      kept.ring.waiting⟩
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      exact kept.ring.inside view hRef0
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      exact kept.ring.size view old hRef0 then_
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      exact kept.ring.items view hRef0 k hk item hAt
  | @queued places places1 back tail slot len asMut room sum wrap write grow =>
    have ⟨hPl, hBk⟩ := Library.ok_pair_inj (hMut0.symm.trans asMut)
    rw [hPl] at hRef0 hBack0
    rw [hBk] at hBack0
    have hLenEq := TcpLayerQueue.update_len write
    have hInside : slot.val < places.length := by
      by_contra outside
      unfold Slice.update at write
      rw [show places.val[slot.val]? = none from List.getElem?_eq_none (by simpa [Slice.length] using outside)] at write
      simp at write
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Slice.update_spec places slot owed hInside)
    obtain rfl := Library.ok_inj (again.symm.trans write)
    have hBackRef := hBack0 (Slice.set places slot owed) hLenEq
    have ⟨startLt, _⟩ := kept.ring.inside places hRef0
    have hRoom : s.owed_len.val < places.val.length := by simpa [Slice.len] using room
    have notFull : ¬ FullRing mem mid := fun ⟨old, read, full⟩ => by
      have : places.val.length = old.val.length := kept.ring.size places old hRef0 read
      have : old.val.length ≤ mid.owed_len.val := full
      have := kept.ring.longer
      omega
    have hGrow : len.val = s.owed_len.val + 1 := by
      have := TcpLayerArrive.add_ok _ _ _ grow; scalar_tac
    have hSum : tail.val = s.owed_start.val + s.owed_len.val := by
      have := TcpLayerArrive.add_ok _ _ _ sum; scalar_tac
    have hSlotMod : slot.val = (s.owed_start.val + s.owed_len.val) % places.val.length := by
      rw [← hSum]
      unfold TcpEffect.wrapAt at wrap
      split at wrap
      · rename_i hGe
        have hSub := TcpLayerArrive.sub_ok _ _ _ wrap
        have hGe' : places.val.length ≤ tail.val := by simpa [Slice.len] using hGe
        have hSlotVal : slot.val = tail.val - places.val.length := by simpa [Slice.len] using hSub.2
        rw [Nat.mod_eq_sub_mod hGe', Nat.mod_eq_of_lt (by omega)]
        exact hSlotVal
      · rename_i hLt
        obtain rfl := Library.ok_inj wrap
        have hLt' : tail.val < places.val.length := by
          have : ¬ (places.val.length ≤ tail.val) := by simpa [Slice.len] using hLt
          omega
        exact (Nat.mod_eq_of_lt hLt').symm
    have longer := kept.ring.longer
    refine ⟨fun view hView => ?_, fun view old hView then_ => ?_, by dsimp only; omega,
      fun view hView k hk item hAt => ?_, fun _ => by dsimp only; omega⟩
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      simp only [Slice.set_val_eq, List.length_set]
      exact ⟨startLt, by omega⟩
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      exact hLenEq.trans (kept.ring.size places old hRef0 then_)
    · obtain rfl := Library.ok_inj (hView.symm.trans hBackRef)
      dsimp only at hk hAt
      simp only [Slice.set_val_eq, List.length_set, List.getElem?_set] at hAt
      split at hAt
      · rename_i hEq
        obtain rfl := Option.some.inj hAt
        have hLast : ¬ k < s.owed_len.val := fun hKlt => by
          have := ring_place_inj hRoom (hKlt.trans hRoom) (hSlotMod.symm.trans hEq)
          omega
        exact (ite_eq_right (by omega)).mpr (hP.resolve_right notFull)
      · rename_i hNe
        have hKlt : k < s.owed_len.val := by
          refine lt_of_le_of_ne (by omega) fun hEq => hNe ?_
          rw [hEq, hSlotMod]
        exact kept.ring.items places hRef0 k hKlt item hAt

theorem close_row_reset {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : arrive.Conn.close_row iR iM eR eM row = ok out) :
    out.reset = row.reset ∧ out.incarnation.state = .Closed := by
  rw [TcpEffect.close_row_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, rfl⟩

private theorem arm_idle_reset {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} (run : alive.Conn.arm_idle iR iM eR eM row = ok out) :
    out.reset = row.reset ∧ out.incarnation.state = row.incarnation.state ∧
      out.incarnation.ends = row.incarnation.ends ∧ rowTos out = rowTos row := by
  rw [TcpEffect.arm_idle_eq] at run
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem keep_alive_due_reset {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.keep_alive_due iR iM eR eM row now = ok out) :
    (out.2.reset = row.reset ∧ (HasFourTuple out.2.incarnation.state →
      HasFourTuple row.incarnation.state ∧ out.2.incarnation.ends = row.incarnation.ends ∧
        rowTos out.2 = rowTos row)) ∨
    (out.1 = true ∧ HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
      out.2.incarnation.state = .Closed ∧
      ∃ seqNo hop tsP tsV tsE,
        out.2.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE) := by
  cases (TcpEffect.keep_alive_due_effect iR iM eR eM row now out).mp run with
  | @abort queued closed elig _ queue delete =>
    obtain ⟨_, _, _, _, _, _, close⟩ := (TcpEffect.delete_timed_out_effect iR iM eR eM _ _ _).mp delete
    obtain ⟨hReset, hClosed⟩ := close_row_reset close
    have hQ : ∃ seqNo hop tsP tsV tsE,
        queued.reset = conn.Reset.Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE := by
      rw [TcpEffect.queue_active_reset_eq] at queue
      simp only [lift, bind_ok] at queue
      obtain ⟨⟨_, _⟩, _, queue⟩ := Library.bind_ok_inv queue
      simp only [uncurry_apply_pair] at queue
      obtain ⟨_, _, queue⟩ := Library.bind_ok_inv queue
      split at queue
      · obtain ⟨_, _, queue⟩ := Library.bind_ok_inv queue
        obtain rfl := Library.ok_inj queue; exact ⟨_, _, _, _, _, rfl⟩
      · obtain rfl := Library.ok_inj queue; exact ⟨_, _, _, _, _, rfl⟩
    obtain ⟨seqNo, hop, tsP, tsV, tsE, hQ⟩ := hQ
    have ⟨hFour, hOpen⟩ : HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed := by
      rcases elig with h | h | h <;> rw [h] <;> exact ⟨trivial, nofun⟩
    exact .inr ⟨rfl, hFour, hOpen, hClosed, seqNo, hop, tsP, tsV, tsE, hReset.trans hQ⟩
  | owed => exact .inl ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
  | owedAck => exact .inl ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
  | restart => exact .inl ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩

private theorem idle_due_reset {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row : conn.Conn B E} {now : U64} {out : Bool × conn.Conn B E}
    (run : alive.Conn.idle_due iR iM eR eM row now = ok out) :
    (out.2.reset = row.reset ∧ (HasFourTuple out.2.incarnation.state →
      HasFourTuple row.incarnation.state ∧ out.2.incarnation.ends = row.incarnation.ends ∧
        rowTos out.2 = rowTos row)) ∨
    (out.1 = true ∧ HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
      out.2.incarnation.state = .Closed ∧
      ∃ seqNo hop tsP tsV tsE,
        out.2.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE) := by
  have rearmReset : ∀ {o : Bool × conn.Conn B E}, TcpEffect.IdleDueRearm iR iM eR eM row now o →
      (o.2.reset = row.reset ∧ (HasFourTuple o.2.incarnation.state →
        HasFourTuple row.incarnation.state ∧ o.2.incarnation.ends = row.incarnation.ends ∧
          rowTos o.2 = rowTos row)) ∨
      (o.1 = true ∧ HasFourTuple row.incarnation.state ∧ row.incarnation.state ≠ .Closed ∧
        o.2.incarnation.state = .Closed ∧
        ∃ seqNo hop tsP tsV tsE,
          o.2.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE) := by
    intro o hR
    cases hR with
    | keepAlive _ keep arm =>
      obtain ⟨hArmR, hArmS, hArmE, hArmT⟩ := arm_idle_reset arm
      rcases keep_alive_due_reset keep with ⟨hKR, hKE⟩ | ⟨hT, -⟩
      · exact .inl ⟨hArmR.trans hKR, fun h =>
          let ⟨hF, hE, hT⟩ := hKE (hArmS ▸ h); ⟨hF, hArmE.trans hE, hArmT.trans hT⟩⟩
      · cases hT
    | keepAliveClosed _ keep => exact keep_alive_due_reset keep
    | noKeepAlive _ arm =>
      obtain ⟨hArmR, hArmS, hArmE, hArmT⟩ := arm_idle_reset arm
      exact .inl ⟨hArmR, fun h => ⟨hArmS ▸ h, hArmE, hArmT⟩⟩
  cases (TcpEffect.idle_due_effect iR iM eR eM row now out).mp run with
  | quiet => exact .inl ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
  | rearm _ _ _ _ arm | answered _ _ _ _ arm => exact rearmReset arm
  | close _ _ _ _ _ _ _ _ close =>
    obtain ⟨hR, hC⟩ := close_row_reset close
    exact .inl ⟨hR, fun h => by rw [hC] at h; exact h.elim⟩

theorem tick_reset_step {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {now : U64} (notFar : now.val < seq.FAR.val)
    (run : output.Conn.tick iR iM eR eM row now = ok out) :
    (out.reset = row.reset ∧ (HasFourTuple out.incarnation.state →
      HasFourTuple row.incarnation.state ∧ out.incarnation.ends = row.incarnation.ends ∧
        rowTos out = rowTos row)) ∨
    (row.incarnation.timers.wake.val ≤ now.val ∧ HasFourTuple row.incarnation.state ∧
      row.incarnation.state ≠ .Closed ∧ out.incarnation.state = .Closed ∧
      ∃ seqNo hop tsP tsV tsE,
        out.reset = .Owed row.incarnation.ends seqNo (rowTos row) hop tsP tsV tsE) := by
  have refreshReset : ∀ {a b : conn.Conn B E},
      conn.Conn.refresh_cold_mask iR iM eR eM a = ok b →
      b.reset = a.reset ∧ b.incarnation.state = a.incarnation.state ∧
        b.incarnation.ends = a.incarnation.ends ∧ rowTos b = rowTos a := by
    intro a b h
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM a
    obtain rfl := Library.ok_inj (h.symm.trans shaped)
    exact ⟨rfl, rfl, rfl, rfl⟩
  have clearReset : ∀ {a b : conn.Conn B E},
      conn.Conn.clear_limited_transmit iR iM eR eM a = ok b →
      b.reset = a.reset ∧ b.incarnation.state = a.incarnation.state ∧
        b.incarnation.ends = a.incarnation.ends ∧ rowTos b = rowTos a := by
    intro a b h
    rw [conn.Conn.clear_limited_transmit_eq] at h
    obtain rfl := Library.ok_inj h
    exact ⟨rfl, rfl, rfl, rfl⟩
  have listenReset : ∀ {a b : conn.Conn B E}, arrive.Conn.passive_back_to_listen iR iM eR eM a = ok b →
      b.reset = a.reset ∧ b.incarnation.state = .Listen := by
    intro a b h
    cases (TcpLayerPassiveBackToListen.passive_back_to_listen_effect iR iM eR eM _ _).mp h with
    | mk again =>
      rw [TcpEffect.listen_again_eq] at again
      obtain rfl := Library.ok_inj again
      unfold TcpLayerPassiveBackToListen.abandon
      split <;> exact ⟨rfl, rfl⟩
  have timeoutReset : ∀ {a b : conn.Conn B E},
      output.Conn.retransmit_timeout iR iM eR eM a now = ok b →
      b.reset = a.reset ∧ (HasFourTuple b.incarnation.state →
        HasFourTuple a.incarnation.state ∧ b.incarnation.ends = a.incarnation.ends ∧
          rowTos b = rowTos a) := by
    intro a b h
    cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect iR iM eR eM a now b).mp h with
    | listen clear _ _ _ _ listen =>
      obtain ⟨hLR, hLS⟩ := listenReset listen
      exact ⟨hLR.trans (clearReset clear).1, fun hF => by rw [hLS] at hF; exact hF.elim⟩
    | close clear _ _ _ _ _ _ _ close =>
      obtain ⟨hCR, -⟩ := clearReset clear
      obtain ⟨hClR, hClS⟩ := close_row_reset close
      exact ⟨hClR.trans hCR, fun hF => by rw [hClS] at hF; exact hF.elim⟩
    | waitingFirst clear _ _ _ backoff =>
      obtain ⟨hCR, hCS, hCE, hCT⟩ := clearReset clear
      cases (TcpEffect.backoff_waiting_first_effect iR iM eR eM _ _ _ _).mp backoff with
      | idle_off => exact ⟨hCR, fun hF => ⟨hCS ▸ hF, hCE, hCT⟩⟩
      | idle_quiet _ _ _ arm _ =>
        obtain ⟨hAR, hAS, hAE, hAT⟩ := arm_idle_reset arm
        exact ⟨hAR.trans hCR, fun hF => ⟨hCS ▸ hAS ▸ hF, hAE.trans hCE, hAT.trans hCT⟩⟩
      | idle_keep_alive _ _ _ arm1 _ owe arm2 =>
        obtain ⟨hA1R, hA1S, hA1E, hA1T⟩ := arm_idle_reset arm1
        obtain ⟨hA2R, hA2S, hA2E, hA2T⟩ := arm_idle_reset arm2
        have hOwe : ∀ {x y : conn.Conn B E}, alive.Conn.owe_keep_alive iR iM eR eM x now = ok y →
            y.reset = x.reset ∧ y.incarnation.state = x.incarnation.state ∧
              y.incarnation.ends = x.incarnation.ends ∧ rowTos y = rowTos x := by
          intro x y hO; cases (TcpEffect.owe_keep_alive_effect iR iM eR eM x now y).mp hO <;> exact ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨hOR, hOS, hOE, hOT⟩ := hOwe owe
        exact ⟨hA2R.trans (hOR.trans (hA1R.trans hCR)),
          fun hF => ⟨hCS ▸ hA1S ▸ hOS ▸ hA2S ▸ hF,
            hA2E.trans (hOE.trans (hA1E.trans hCE)),
            hA2T.trans (hOT.trans (hA1T.trans hCT))⟩⟩
    | retransmit clear _ _ _ _ _ _ refresh _ _ _ rearm =>
      obtain ⟨hCR, hCS, hCE, hCT⟩ := clearReset clear
      obtain ⟨hRR, hRS, hRE, hRT⟩ := refreshReset refresh
      cases rearm with
      | keep _ => exact ⟨hRR.trans hCR, fun hF => ⟨hCS ▸ hRS ▸ hF, hRE.trans hCE, hRT.trans hCT⟩⟩
      | arm _ arm =>
        obtain ⟨hAR, hAS, hAE, hAT⟩ := arm_idle_reset arm
        exact ⟨hAR.trans (hRR.trans hCR),
          fun hF => ⟨hCS ▸ hRS ▸ hAS ▸ hF, hAE.trans (hRE.trans hCE), hAT.trans (hRT.trans hCT)⟩⟩
  have retransReset : ∀ {a b : conn.Conn B E}, TcpEffect.TickRetransRun iR iM eR eM a now b →
      b.reset = a.reset ∧ (HasFourTuple b.incarnation.state →
        HasFourTuple a.incarnation.state ∧ b.incarnation.ends = a.incarnation.ends ∧
          rowTos b = rowTos a) := by
    intro a b hR
    cases hR with
    | not_due => exact ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
    | timeout _ _ timeout => exact timeoutReset timeout
    | ecn_hold_none _ _ _ _ refresh | ecn_hold_deferred_wait _ _ _ _ _ refresh =>
      obtain ⟨hRR, hRS, hRE, hRT⟩ := refreshReset refresh; exact ⟨hRR, fun h => ⟨hRS ▸ h, hRE, hRT⟩⟩
    | ecn_hold_deferred_due _ _ _ _ _ _ refresh timeout =>
      obtain ⟨hRR, hRS, hRE, hRT⟩ := refreshReset refresh
      obtain ⟨hTR, hTE⟩ := timeoutReset timeout
      exact ⟨hTR.trans hRR, fun h => let ⟨hF, hE, hT⟩ := hTE h; ⟨hRS ▸ hF, hE.trans hRE, hT.trans hRT⟩⟩
  have tailReset : ∀ {a b : conn.Conn B E}, TcpEffect.TickTailRun iR iM eR eM a now b →
      b.reset = a.reset ∧ (HasFourTuple b.incarnation.state →
        HasFourTuple a.incarnation.state ∧ b.incarnation.ends = a.incarnation.ends ∧
          rowTos b = rowTos a) := by
    intro a b hT
    cases hT with
    | not_due | persist_due => exact ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
    | probing _ _ probes tail =>
      cases tail with
      | early => exact ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
      | ended _ timeout | owed _ timeout =>
        rcases TcpEffect.probe_timeout_cases probes timeout with ⟨-, -, count⟩ | ⟨-, -, rfl⟩
        · cases count with
          | listen _ _ _ _ listen =>
            obtain ⟨hLR, hLS⟩ := listenReset listen
            exact ⟨hLR, fun hF => ((congrArg HasFourTuple hLS).mp hF).elim⟩
          | close _ _ _ _ _ _ _ close =>
            obtain ⟨hClR, hClS⟩ := close_row_reset close
            exact ⟨hClR, fun hF => ((congrArg HasFourTuple hClS).mp hF).elim⟩
        · exact ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
  have wakeLe : TcpEffect.tickWakeDue row now = true → row.incarnation.timers.wake.val ≤ now.val := fun hW => by
    rcases TcpEffect.tickWakeDue_iff.mp hW with ⟨hLe, _⟩ | ⟨rfl, _⟩
    · exact hLe
    · exact absurd notFar (Nat.lt_irrefl _)
  cases TcpEffect.tick_to_run iR iM eR eM run with
  | quiet => exact .inl ⟨rfl, fun h => ⟨h, rfl, rfl⟩⟩
  | time_wait_close _ _ close =>
    obtain ⟨hR, hC⟩ := close_row_reset close
    exact .inl ⟨hR, fun h => by rw [hC] at h; exact h.elim⟩
  | fin_wait_2_deleted _ _ _ delete =>
    rw [TcpEffect.flush_and_close_eq] at delete
    obtain ⟨hR, hC⟩ := close_row_reset delete
    exact .inl ⟨hR, fun h => by rw [hC] at h; exact h.elim⟩
  | idle_closed _ wakeDue _ idle =>
    rcases idle_due_reset idle with hSame | ⟨-, hFour, hOpen, hClosed, hOwed⟩
    · exact .inl hSame
    · exact .inr ⟨wakeLe wakeDue, hFour, hOpen, hClosed, hOwed⟩
  | timers _ _ _ idle retrans tail =>
    obtain ⟨hTR, hTE⟩ := tailReset tail
    obtain ⟨hRR, hRE⟩ := retransReset retrans
    rcases idle_due_reset idle with ⟨hIR, hIE⟩ | ⟨hT, -⟩
    · exact .inl ⟨hTR.trans (hRR.trans hIR), fun h =>
        let ⟨hF2, hE2, hT2⟩ := hTE h; let ⟨hF1, hE1, hT1⟩ := hRE hF2; let ⟨hF0, hE0, hT0⟩ := hIE hF1
        ⟨hF0, hE2.trans (hE1.trans hE0), hT2.trans (hT1.trans hT0)⟩⟩
    · cases hT

theorem plan_row_reset_ends {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {key : Std.Array U8 32#usize} {micros : Std.U64}
    {built next : output.Built} {now : U64} {result : U8}
    (run : plan_row iR iM eR eM row key micros built now = ok (result, out, next)) :
    out.reset = row.reset ∧ out.incarnation.state = row.incarnation.state ∧
      out.incarnation.ends = row.incarnation.ends ∧ rowTos out = rowTos row := by
  have segTail : ∀ {cur : conn.Conn B E} {plan : output.Plan},
      (if plan.seq < cur.incarnation.send.max then do
        let i3 ← lift (arrive.SYN ||| arrive.FIN)
        let i4 ← lift (plan.flags &&& i3)
        let b1 ← output.Conn.probing iR iM eR eM cur
        if (plan.text > 0#u64) || (i4 != 0#u8) || b1 then do
          let b2 ← arrive.Conn.retransmission_allowed iR iM eR eM cur plan.flags now
          if b2 then do
            let o ← output.Conn.build iR iM eR eM cur plan
            match o with
            | none => ok (0#u8, cur, built)
            | some b3 => ok (1#u8, cur, b3)
          else do
            let b3 ← seq.reached cur.incarnation.timers.persist now
            let t ← if b3 then conn.Timers.settle { cur.incarnation.timers with persist := seq.FAR }
              else ok cur.incarnation.timers
            let o ← output.Conn.plan_ack iR iM eR eM { cur with incarnation := { cur.incarnation with timers := t } }
            match o with
            | none => ok (0#u8, { cur with incarnation := { cur.incarnation with timers := t }, owes := false }, built)
            | some ack => do
              let o1 ← output.Conn.build iR iM eR eM { cur with incarnation := { cur.incarnation with timers := t } } ack
              match o1 with
              | none => ok (0#u8, { cur with incarnation := { cur.incarnation with timers := t } }, built)
              | some b4 => ok (1#u8, { cur with incarnation := { cur.incarnation with timers := t } }, b4)
        else do
          let o ← output.Conn.build iR iM eR eM cur plan
          match o with
          | none => ok (0#u8, cur, built)
          | some b2 => ok (1#u8, cur, b2)
      else do
        let o ← output.Conn.build iR iM eR eM cur plan
        match o with
        | none => ok (0#u8, cur, built)
        | some b2 => ok (1#u8, cur, b2)) = ok (result, out, next) →
      out.reset = cur.reset ∧ out.incarnation.state = cur.incarnation.state ∧
        out.incarnation.ends = cur.incarnation.ends ∧ rowTos out = rowTos cur := by
    intro cur plan hSeg
    split at hSeg
    · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
      split at hSeg
      · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
        split at hSeg
        · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
          cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
        · obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
          obtain ⟨_, _, hSeg⟩ := Library.bind_ok_inv hSeg
          obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
          cases o with
          | none => have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨o1, _, hSeg⟩ := Library.bind_ok_inv hSeg
            cases o1 <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
        cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
    · obtain ⟨o, _, hSeg⟩ := Library.bind_ok_inv hSeg
      cases o <;> (have ⟨_, hOut, _⟩ := ok_triple_inj hSeg; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
  rw [TcpEffect.plan_row_eq] at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨want, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨seated, seat, run⟩ := Library.bind_ok_inv run
  have hSeated : seated.reset = row.reset ∧ seated.incarnation.state = row.incarnation.state ∧
      seated.incarnation.ends = row.incarnation.ends ∧ rowTos seated = rowTos row := by
    cases want
    · simp only [Bool.false_eq_true, ↓reduceIte] at seat
      obtain rfl := Library.ok_inj seat; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at seat
      rw [TcpEffect.seat_syn_iss_eq] at seat
      obtain ⟨_, _, seat⟩ := Library.bind_ok_inv seat
      obtain ⟨iss, _, seat⟩ := Library.bind_ok_inv seat
      obtain ⟨s1, hSeat, seat⟩ := Library.bind_ok_inv seat
      obtain rfl := Library.ok_inj seat
      cases (TcpEffect.seat_iss_effect iR iM eR eM _ iss s1).mp hSeat <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨resumed, resume, run⟩ := Library.bind_ok_inv run
  have hResumed : resumed.reset = row.reset ∧ resumed.incarnation.state = row.incarnation.state ∧
      resumed.incarnation.ends = row.incarnation.ends ∧ rowTos resumed = rowTos row := by
    obtain ⟨_, _, rfl⟩ := TcpEffect.resume_wait_shape resume
    exact hSeated
  obtain ⟨choice, _, run⟩ := Library.bind_ok_inv run
  cases choice with
  | Nothing => have ⟨_, hOut, _⟩ := ok_triple_inj run; subst hOut; exact hResumed
  | Held =>
    obtain ⟨_, held, done⟩ := Library.bind_ok_inv run
    have ⟨_, hOut, _⟩ := ok_triple_inj done; subst hOut
    cases (TcpEffect.hold_effect iR iM eR eM _ now _).mp held with
    | mk arm _ _ =>
      cases (TcpEffect.arm_persist_effect iR iM eR eM _ now _).mp arm <;> exact hResumed
  | Segment plan =>
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, row3⟩, idle, run⟩ := Library.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have hRow3 : row3.reset = row.reset ∧ row3.incarnation.state = row.incarnation.state ∧
            row3.incarnation.ends = row.incarnation.ends ∧ rowTos row3 = rowTos row := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape iR iM eR eM idle
          exact hResumed
        split at run
        · have ⟨_, hOut, _⟩ := ok_triple_inj run; subst hOut; exact hRow3
        · obtain ⟨hR, hS, hE, hT⟩ := segTail run
          exact ⟨hR.trans hRow3.1, hS.trans hRow3.2.1, hE.trans hRow3.2.2.1, hT.trans hRow3.2.2.2⟩
      · obtain ⟨hR, hS, hE, hT⟩ := segTail run
        exact ⟨hR.trans hResumed.1, hS.trans hResumed.2.1, hE.trans hResumed.2.2.1, hT.trans hResumed.2.2.2⟩
    · obtain ⟨hR, hS, hE, hT⟩ := segTail run
      exact ⟨hR.trans hResumed.1, hS.trans hResumed.2.1, hE.trans hResumed.2.2.1, hT.trans hResumed.2.2.2⟩

private theorem reset_trans_left {B E : Type} {a b c : conn.Conn B E}
    (h : c.reset = b.reset) (hba : b.reset = a.reset := by rfl) : c.reset = a.reset := h.trans hba

private theorem reset_trans_right {B E : Type} {a b c : conn.Conn B E}
    (h : b.reset = a.reset) (hcb : c.reset = b.reset := by rfl) : c.reset = a.reset := hcb.trans h

theorem sent_reset_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM row built now = ok out) : out.reset = row.reset := by
  have again : ∀ {a b : conn.Conn B E} {start text prevMax : U64},
      output.Conn.resent iR iM eR eM a start text prevMax = ok b → b.reset = a.reset := by
    intro a b start text prevMax hRun
    cases (TcpEffect.resent_effect iR iM eR eM a start text prevMax b).mp hRun <;> rfl
  have chilled : ∀ {a b : conn.Conn B E} {plan : output.Plan} {prevMax endSeq now' : U64},
      output.Conn.sent_cold iR iM eR eM a plan prevMax endSeq now' = ok b → b.reset = a.reset := by
    intro a b plan prevMax endSeq now' hRun
    rw [(TcpLayerTopTimersBurstSent.sent_cold_fields iR iM eR eM _ _ _ _ _ _ hRun).1]
  match (TcpEffect.sent_effect iR iM eR eM row built now out).mp run with
  | .mk (self1 := s1) (self2 := s2) (self3 := s3) (self4 := s4) (self5 := s5) (self6 := s6) (self7 := s7)
      (resend_run := resend) (idle_run := idle) (end_run := ends) (karn_run := karn) (skip_run := skip) (ack_run := ack)
      (retrans_run := retrans) (syn_fin_cold_run := cold) (tail_run := tail) .. =>
    have h1 : s1.reset = row.reset := by
      cases resend with
      | no_resend _ | waits _ _ _ => rfl
      | resent_text _ _ hRun | resent_empty _ _ _ hRun => exact reset_trans_left (again hRun)
    have h2 : s2.reset = s1.reset := by
      cases idle with
      | off _ => rfl
      | on _ hRun => rw [TcpEffect.idle_sent_eq] at hRun; obtain rfl := Library.ok_inj hRun; rfl
    have h3 : s3.reset = s2.reset := by
      cases ends with
      | plain _ _ | syn_only _ _ _ _ _ => rfl
      | with_fin _ _ _ _ _ hRun _ _ =>
        rw [(TcpLayerTopTimersBurstSent.after_fin_sent_fields iR iM eR eM _ _ hRun).1]
    have h4 : s4.reset = s3.reset := by
      cases karn with
      | skip _ => rfl
      | karn _ hRun => rw [TcpLayerTopTimersBurstSent.sent_karn_fields iR iM eR eM _ _ _ _ _ _ hRun]
    obtain ⟨_, rfl, -⟩ := TcpLayerTopTimersBurstSent.sent_skip_next skip
    have h5 : s5.reset = s4.reset := by
      cases ack with
      | no_ack _ => rfl
      | ack_syn _ _ hRun => cases (TcpEffect.offered_syn_effect iR iM eR eM _ _ _).mp hRun; rfl
      | ack _ _ hRun => cases (TcpEffect.offered_effect iR iM eR eM _ _ _).mp hRun; rfl
    have h6 : s6.reset = s5.reset := by
      cases retrans with
      | skip _ | empty _ _ _ | text_hot _ _ _ _ => rfl
      | text_cold _ _ _ _ hRun => exact reset_trans_right (reset_trans_left (chilled hRun))
    have h7 : s7.reset = s6.reset := by
      cases cold with
      | skip _ => rfl
      | cold _ _ _ hRun => exact chilled hRun
    have h8 : out.reset = s7.reset := by
      match tail with
      | .mk (unsent := unsent) (self8 := s8) (self9 := s9) (moreText := more) _ armed settled _ =>
        have timed {changed} : (TcpEffect.sentPersist s7 built.plan unsent now changed).1.reset = s7.reset := by
          unfold TcpEffect.sentPersist; split_ifs <;> rfl
        have a8 : s8.reset = s7.reset := by
          cases armed with
          | off _ => exact timed
          | on _ hRun => exact (reset_trans_left (arm_idle_reset hRun).1).trans timed
        have a9 : s9.reset = s8.reset := by cases settled <;> rfl
        have a10 : (TcpEffect.sentFinalRow s9 more).reset = s9.reset := by
          unfold TcpEffect.sentFinalRow; split <;> rfl
        exact a10.trans (a9.trans a8)
    exact h8.trans (h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))))

theorem refused_after_sent_reset_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan}
    (run : output.Conn.refused_after_sent iR iM eR eM row plan = ok out) : out.reset = row.reset := by
  cases TcpEffect.refused_after_sent_to_run iR iM eR eM run <;> rfl

theorem arm_deferred_first_reset_eq {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row out : conn.Conn B E} {plan : output.Plan} {now : U64}
    (run : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok out) : out.reset = row.reset := by
  rw [TcpEffect.arm_deferred_first_eq] at run
  obtain rfl := Library.ok_inj run
  split <;> exact rfl

end TcpLayerTopEmptyOwed
