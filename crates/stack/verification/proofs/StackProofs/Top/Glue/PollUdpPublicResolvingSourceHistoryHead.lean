import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheckQueue
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpEgressRuns
import UdpLayer.Top.MatchedLists
import UdpLayer.Top.QueueRemoved
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietFrame
import UdpLayer.Top.SocketsKept

/-! # A datagram of a queue, when native code chooses it, takes it out or has it wait

- `PublicSourceBody.with_selection`: the sender selection and how many datagrams wait;
- `PublicSourceBody.row_rechecked`: the sources of one row checked again;
- `PublicSourceBody.left`: a datagram leaves its row, whatever its kind and place, and
  the entries behind it move up one place;
- `PublicSourceBody.waiting`: a datagram waits for a lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- `e` with its index `pos`. -/
def PublicSourceEntry.at_ (e : PublicSourceEntry) (pos : Nat) : PublicSourceEntry :=
  match e with
  | .wildcard t => .wildcard { t with pos := pos }
  | .named t => .named { t with pos := pos }
  | .bootstrap t => .bootstrap { t with pos := pos }

/-- `g` on the entries of row `i`, and the others as they are. -/
def PublicSourceEntry.onRow (i : Usize) (g : PublicSourceEntry → PublicSourceEntry) (e : PublicSourceEntry) :
    PublicSourceEntry := if e.slot = i then g e else e

/-- The index of what was at `pos` once the entry at `k` left. -/
def indexLeft (k pos : Nat) : Nat := if k < pos then pos - 1 else pos

/-- What is queued after the entry at index `k` of row `i` left: without it, and the
entries behind it one place on. -/
def publicSourceLeft (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : List PublicSourceEntry :=
  (entries.filter fun e => !decide (e.slot = i ∧ e.pos = k)).map (.onRow i fun e => e.at_ (indexLeft k e.pos))

@[simp] theorem PublicSourceEntry.at_occ (e : PublicSourceEntry) (p : Nat) : (e.at_ p).occ = e.occ := by cases e <;> rfl
@[simp] theorem PublicSourceEntry.at_slot (e : PublicSourceEntry) (p : Nat) : (e.at_ p).slot = e.slot := by
  cases e <;> rfl
@[simp] theorem PublicSourceEntry.at_pos (e : PublicSourceEntry) (p : Nat) : (e.at_ p).pos = p := by cases e <;> rfl

@[simp] theorem PublicSourceEntry.at_wait (e : PublicSourceEntry) (p : Nat) : (e.at_ p).wait = e.wait := by
  cases e <;> rfl

theorem PublicSourceEntry.at_match {e : PublicSourceEntry} {p : Nat} {pay : List U8} {m : Meta}
    (h : e.Match pay m) : (e.at_ p).Match pay m :=
  ⟨by cases e <;> exact h.entry, by rw [e.at_wait]; exact h.wait⟩

theorem PublicSourceEntry.at_phase {e : PublicSourceEntry} {p : Nat} {c : Cfg} (h : e.QueuedPhase c) :
    (e.at_ p).QueuedPhase c := by cases e <;> exact h

theorem publicSourceAt_map {f : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (f e).slot = e.slot ∧ (f e).pos = e.pos) (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    publicSourceAt (entries.map f) i k = publicSourceAt entries i k := by
  unfold publicSourceAt
  rw [List.any_map]
  congr 1; funext e
  simp [(keeps e).1, (keeps e).2]

theorem PublicSourceEntry.onRow_slot {i : Usize} {g : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (g e).slot = e.slot) (e : PublicSourceEntry) : (e.onRow i g).slot = e.slot := by
  unfold onRow; split
  · exact keeps e
  · rfl

theorem PublicSourceEntry.onRow_occ {i : Usize} {g : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (g e).occ = e.occ) (e : PublicSourceEntry) : (e.onRow i g).occ = e.occ := by
  unfold onRow; split
  · exact keeps e
  · rfl

theorem PublicSourceEntry.onRow_here {i : Usize} {g : PublicSourceEntry → PublicSourceEntry} {e : PublicSourceEntry}
    (h : e.slot = i) : e.onRow i g = g e := ite_eq_left h

theorem PublicSourceEntry.onRow_other {i : Usize} {g : PublicSourceEntry → PublicSourceEntry} {e : PublicSourceEntry}
    (h : e.slot ≠ i) : e.onRow i g = e := ite_eq_right h

/-- Entries of other rows are the same ones. -/
theorem publicSource_onRow_others {entries : List PublicSourceEntry} {i : Usize}
    {g : PublicSourceEntry → PublicSourceEntry} (keeps : ∀ e, (g e).slot = e.slot) (e : PublicSourceEntry)
    (other : e.slot ≠ i) : e ∈ entries.map (.onRow i g) ↔ e ∈ entries := by
  constructor
  · intro h
    obtain ⟨o, ho, eq⟩ := List.mem_map.mp h
    have : o.slot ≠ i := by rw [← PublicSourceEntry.onRow_slot (i := i) keeps o, eq]; exact other
    rw [PublicSourceEntry.onRow_other this] at eq
    exact eq ▸ ho
  · exact fun h => List.mem_map.mpr ⟨e, h, PublicSourceEntry.onRow_other other⟩

/-- Two entries of one row do not share an index. -/
theorem publicSource_same_place {entries : List PublicSourceEntry}
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) {a b : PublicSourceEntry}
    (ha : a ∈ entries) (hb : b ∈ entries) (slot : a.slot = b.slot) (pos : a.pos = b.pos) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact absurd pos (List.pairwise_iff_getElem.mp ordered i j hi hj lt slot).ne
  · rfl
  · exact absurd pos.symm (List.pairwise_iff_getElem.mp ordered j i hj hi lt slot.symm).ne

/-- An entry left on row `i` is an old one, at its new index. -/
theorem mem_publicSourceLeft {entries : List PublicSourceEntry} {i : Usize} {k : Nat} {e : PublicSourceEntry} :
    e ∈ publicSourceLeft entries i k ↔ ∃ o ∈ entries, ¬ (o.slot = i ∧ o.pos = k) ∧
      e = o.onRow i fun e => e.at_ (indexLeft k e.pos) := by
  unfold publicSourceLeft
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact ⟨fun ⟨o, ⟨ho, n⟩, eq⟩ => ⟨o, ho, n, eq.symm⟩, fun ⟨o, ho, n, eq⟩ => ⟨o, ⟨ho, n⟩, eq.symm⟩⟩

/-- None of `entries` was there: all stay. -/
theorem publicSourceLeft_ordinary {entries : List PublicSourceEntry} {i : Usize} {k : Nat}
    (ordinary : publicSourceAt entries i k = false) :
    publicSourceLeft entries i k = entries.map (.onRow i fun e => e.at_ (indexLeft k e.pos)) := by
  unfold publicSourceLeft
  rw [List.filter_eq_self.mpr fun e he => ?_]
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact fun here => Bool.false_ne_true (ordinary.symm.trans (publicSourceAt_iff.mpr ⟨e, he, here⟩))

/-- The entry `e` left: the others stay. -/
theorem publicSourceLeft_split {before behind : List PublicSourceEntry} {e : PublicSourceEntry}
    (ordered : (before ++ e :: behind).Pairwise fun a b => a.slot = b.slot → a.pos < b.pos) :
    publicSourceLeft (before ++ e :: behind) e.slot e.pos =
      (before ++ behind).map (.onRow e.slot fun o => o.at_ (indexLeft e.pos o.pos)) := by
  obtain ⟨_, later, first⟩ := List.pairwise_append.mp ordered
  have others : ∀ o ∈ before ++ behind, ¬ (o.slot = e.slot ∧ o.pos = e.pos) := fun o ho ⟨slot, pos⟩ =>
    (List.mem_append.mp ho).elim (fun h => (first o h e List.mem_cons_self slot).ne pos)
      fun h => ((List.pairwise_cons.mp later).1 o h slot.symm).ne pos.symm
  unfold publicSourceLeft
  rw [List.filter_append, List.filter_cons_of_neg (by simp), ← List.filter_append,
    List.filter_eq_self.mpr fun o ho => by
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]; exact others o ho]

theorem publicSourceAt_left (entries : List PublicSourceEntry) (i : Usize) (k j : Nat) :
    publicSourceAt (publicSourceLeft entries i k) i j = publicSourceAt entries i (if j < k then j else j + 1) := by
  rw [Bool.eq_iff_iff, publicSourceAt_iff, publicSourceAt_iff]
  constructor
  · rintro ⟨_, h, slot, pos⟩
    obtain ⟨o, ho, other, rfl⟩ := mem_publicSourceLeft.mp h
    rw [PublicSourceEntry.onRow_slot (fun e => e.at_slot _)] at slot
    rw [PublicSourceEntry.onRow_here slot, PublicSourceEntry.at_pos] at pos
    have : o.pos ≠ k := fun z => other ⟨slot, z⟩
    refine ⟨o, ho, slot, ?_⟩
    unfold indexLeft at pos
    split at pos <;> split <;> omega
  · rintro ⟨o, ho, slot, pos⟩
    refine ⟨_, mem_publicSourceLeft.mpr ⟨o, ho, fun z => ?_, rfl⟩,
      by rw [PublicSourceEntry.onRow_slot (fun e => e.at_slot _)]; exact slot, ?_⟩
    · split at pos <;> omega
    · rw [PublicSourceEntry.onRow_here slot, PublicSourceEntry.at_pos, indexLeft]
      split at pos <;> split <;> omega

/-- Moving the indexes from `k` on down by one reads the same entries one place earlier. -/
theorem publicOrdinaryFrom_shift {entries entries' : List PublicSourceEntry} {i : Usize} (es : List Meta) :
    ∀ k, (∀ j, k ≤ j → publicSourceAt entries' i j = publicSourceAt entries i (j + 1)) →
      publicOrdinaryFrom entries' i k es = publicOrdinaryFrom entries i (k + 1) es := by
  induction es with
  | nil => intro k _; rfl
  | cons m rest ih =>
    intro k keeps
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_append,
      publicOrdinaryFrom_one, publicOrdinaryFrom_one, keeps k (Nat.le_refl k)]
    exact congrArg _ (ih (k + 1) fun j past => keeps j (by omega))

/-- How many of the indexes before `k` are ordinary: the place of the packet the datagram at
`k` stands for, if it is ordinary. -/
def publicOrdinaryBefore (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : Nat :=
  ((List.range k).filter fun j => !publicSourceAt entries i j).length

/-- As many ordinary indexes stand before two ordinary ones only if they are one. -/
theorem publicOrdinaryBefore_inj {entries : List PublicSourceEntry} {i : Usize} {j k : Nat}
    (at_j : publicSourceAt entries i j = false) (at_k : publicSourceAt entries i k = false)
    (same_ : publicOrdinaryBefore entries i j = publicOrdinaryBefore entries i k) : j = k := by
  have less {a b : Nat} (ordinary : publicSourceAt entries i a = false) (lt : a < b) :
      publicOrdinaryBefore entries i a < publicOrdinaryBefore entries i b := by
    have := ((List.range_sublist.mpr lt).filter fun j => !publicSourceAt entries i j).length_le
    rw [List.range_succ, List.filter_append, List.length_append,
      show [a].filter (fun j => !publicSourceAt entries i j) = [a] from by simp [ordinary]] at this
    exact this
  rcases Nat.lt_trichotomy j k with lt | eq | lt
  · exact ((less at_j lt).ne same_).elim
  · exact eq
  · exact ((less at_k lt).ne same_.symm).elim

theorem publicOrdinaryFrom_take_length (entries : List PublicSourceEntry) (i : Usize) {es : List Meta} :
    ∀ {k : Nat}, k ≤ es.length → (publicOrdinaryFrom entries i 0 (es.take k)).length = publicOrdinaryBefore entries i k
  | 0, _ => rfl
  | k + 1, inside => by
    rw [← List.take_concat_get' es k inside, publicOrdinaryFrom_append, publicOrdinaryFrom_one, List.length_append,
      publicOrdinaryFrom_take_length entries i (Nat.le_of_lt inside), List.length_take_of_le (Nat.le_of_lt inside),
      Nat.zero_add, publicOrdinaryBefore, publicOrdinaryBefore, List.range_succ, List.filter_append, List.length_append]
    cases this_ : publicSourceAt entries i k <;> simp [this_]

/-- The ordinary entries before, at and behind index `k`. -/
theorem publicOrdinaryFrom_split (entries : List PublicSourceEntry) (i : Usize) {k : Nat} {es : List Meta}
    (here : k < es.length) :
    publicOrdinaryFrom entries i 0 es = publicOrdinaryFrom entries i 0 (es.take k) ++
      (if publicSourceAt entries i k then [] else [es[k]]) ++ publicOrdinaryFrom entries i (k + 1) (es.drop (k + 1)) := by
  conv_lhs => rw [← List.take_append_drop k es, List.drop_eq_getElem_cons here,
    show es[k] :: es.drop (k + 1) = [es[k]] ++ es.drop (k + 1) from rfl]
  rw [publicOrdinaryFrom_append, publicOrdinaryFrom_append, publicOrdinaryFrom_one, List.append_assoc,
    List.length_take_of_le (Nat.le_of_lt here), Nat.zero_add]
  rfl

/-- The ordinary entries without the one at index `k`. -/
theorem publicOrdinaryFrom_left (entries : List PublicSourceEntry) (i : Usize) {k : Nat} {es : List Meta}
    (here : k < es.length) :
    publicOrdinaryFrom (publicSourceLeft entries i k) i 0 (es.eraseIdx k) =
      if publicSourceAt entries i k then publicOrdinaryFrom entries i 0 es
      else (publicOrdinaryFrom entries i 0 es).eraseIdx (publicOrdinaryBefore entries i k) := by
  have size := List.length_take_of_le (Nat.le_of_lt here)
  rw [publicOrdinaryFrom_split entries i here, List.eraseIdx_eq_take_drop_succ, publicOrdinaryFrom_append, size,
    Nat.zero_add, publicOrdinaryFrom_shift _ k fun j past => by rw [publicSourceAt_left, ite_eq_right (by omega)],
    publicOrdinaryFrom_congr (entries := entries) fun j _ lt => by rw [publicSourceAt_left, ite_eq_left (by omega)]]
  split
  · rw [List.append_nil]
  · rw [← publicOrdinaryFrom_take_length entries i (Nat.le_of_lt here), List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self]
    rfl

/-- The entry at index `k` of row `i` waits for `wait`, and the others for what they did. A datagram from
0.0.0.0 waits for nothing. -/
def PublicSourceEntry.withWait (wait : UdpLookup) : PublicSourceEntry → PublicSourceEntry
  | .wildcard t => .wildcard { t with wait := wait }
  | .named t => .named { t with wait := wait }
  | .bootstrap t => .bootstrap t

@[simp] theorem PublicSourceEntry.withWait_occ (w : UdpLookup) (e : PublicSourceEntry) : (e.withWait w).occ = e.occ := by
  cases e <;> rfl
@[simp] theorem PublicSourceEntry.withWait_slot (w : UdpLookup) (e : PublicSourceEntry) : (e.withWait w).slot = e.slot := by
  cases e <;> rfl
@[simp] theorem PublicSourceEntry.withWait_pos (w : UdpLookup) (e : PublicSourceEntry) : (e.withWait w).pos = e.pos := by
  cases e <;> rfl

theorem PublicSourceEntry.withWait_wait {e : PublicSourceEntry} (v6 : e.occ.isV6) (w : UdpLookup) :
    (e.withWait w).wait = w := by
  cases e with
  | wildcard | named => rfl
  | bootstrap => exact v6.elim

theorem PublicSourceEntry.withWait_phase {e : PublicSourceEntry} {w : UdpLookup} {c : Cfg} (h : e.QueuedPhase c) :
    (e.withWait w).QueuedPhase c := by cases e <;> exact h

/-- The entry waits for `w`, and its native entry says so. -/
theorem PublicSourceEntry.Match.waiting {e : PublicSourceEntry} {pay : List U8} {m : Meta} (h : e.Match pay m)
    {w : UdpLookup} (is_ : (e.withWait w).wait = w) : (e.withWait w).Match pay (waitingFor w.native m) :=
  ⟨by cases e with
      | wildcard t => exact ColdWildcardEntryMatch.of_fields h.entry rfl rfl rfl rfl rfl rfl
      | named t =>
        have entry : ExplicitUdpEntry t.occ t.check pay m := h.entry
        exact (⟨entry.localEq, entry.remoteEq, entry.portEq, entry.entryEq, entry.octetsEq, entry.lenEq,
          entry.allowed⟩ :
          ExplicitUdpEntry t.occ t.check pay (waitingFor w.native m))
      | bootstrap t => exact BootstrapUdpEntry.waiting h.entry _,
    by rw [is_]; rfl⟩

/-- The entries once the one at index `k` of row `i` waits for `wait`. -/
def publicSourceWaits (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (wait : UdpLookup) :
    List PublicSourceEntry := entries.map fun e => if e.slot = i ∧ e.pos = k then e.withWait wait else e

theorem publicSourceAt_waits (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (wait : UdpLookup) (j : Usize)
    (p : Nat) : publicSourceAt (publicSourceWaits entries i k wait) j p = publicSourceAt entries j p :=
  publicSourceAt_map (fun e => by split <;> simp) entries j p

/-- When the entry at index `k` is ordinary no entry changes. -/
theorem publicSourceWaits_ordinary {entries : List PublicSourceEntry} {i : Usize} {k : Nat} {wait : UdpLookup}
    (ordinary : publicSourceAt entries i k = false) : publicSourceWaits entries i k wait = entries := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id entries)
  rw [ite_eq_right fun here => by rw [publicSourceAt_iff.mpr ⟨e, he, here⟩] at ordinary; cases ordinary]
  rfl

section Queue

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
  {ports boots : List Udp.Host.ReceivePort} {entries : List PublicSourceEntry} {i : Usize} {q q' : Queue U P}
  {pending : List Udp.Host.PendingSend} {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}

/-- What row `i`'s packets are once the datagram at index `k` left its queue. -/
def publicPendingLeft (entries : List PublicSourceEntry) (i : Usize) (k : Nat)
    (pending : List Udp.Host.PendingSend) : List Udp.Host.PendingSend :=
  if publicSourceAt entries i k then pending else pending.eraseIdx (publicOrdinaryBefore entries i k)

/-- The queue without the datagram at `place`: each other one stands for what it did. -/
theorem PublicSourceTxQueue.left {place : Usize}
    (queue : PublicSourceTxQueue mem c ports boots entries i q pending es met pay) (here : place.val < es.length)
    (out : RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst q es met pay place
      q' es' met' pay') :
    PublicSourceTxQueue mem c ports boots (publicSourceLeft entries i place.val) i q'
      (publicPendingLeft entries i place.val pending) es' met' pay' := by
  have older : es'.map (waitingOf pay'.val) = (es.eraseIdx place.val).map (waitingOf pay.val) := by
    rw [out.others, List.eraseIdx_map]
  have ordinary := publicOrdinaryFrom_left entries i here
  refine ⟨out.view, fun e he at_ => ?_, ?_, fun m hm => ?_, out.size ▸ out.packed queue.packed⟩
  · obtain ⟨o, ho, other, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot fun e => e.at_slot _] at at_
    rw [PublicSourceEntry.onRow_here at_, PublicSourceEntry.at_pos]
    obtain ⟨m, get, entry⟩ := queue.tracked o ho at_
    have pos : o.pos ≠ place.val := fun z => other ⟨at_, z⟩
    have get' : (es.eraseIdx place.val)[indexLeft place.val o.pos]? = some m := by
      rw [List.getElem?_eraseIdx, indexLeft, ← get]
      split <;> split <;> first | omega | exact congrArg (es[·]?) (by omega)
    obtain ⟨m', now, same_⟩ := older_get older get'
    exact ⟨m', now, PublicSourceEntry.at_match (entry.same same_)⟩
  · refine RetainedSendOf.waited ?_ (publicOrdinaryFrom_waited _ _ _ older)
    rw [ordinary, publicPendingLeft]
    split
    · exact queue.ordinary
    · exact forall₂_eraseIdx queue.ordinary _
  · obtain ⟨m₀, was, same_⟩ := older_mem (publicOrdinaryFrom_waited _ i 0 older) hm
    rw [isBootstrapMeta_same same_]
    rw [ordinary] at was
    split at was
    · exact queue.plain _ was
    · exact queue.plain _ (List.mem_of_mem_eraseIdx was)

/-- What row `i`'s packets are once the datagram at index `k` of its queue waits for `hop`. -/
def publicPendingWaits (entries : List PublicSourceEntry) (i : Usize) (k : Nat) (hop : U128)
    (pending : List Udp.Host.PendingSend) : List Udp.Host.PendingSend :=
  if publicSourceAt entries i k then pending
  else pending.modify (publicOrdinaryBefore entries i k) (udpPacketWaiting · hop)

/-- The queue once the datagram at `place`, to an IPv6 remote if it is one of `entries`, waits for `hop`. -/
theorem PublicSourceTxQueue.waits {place : Nat} {hop : U128}
    (queue : PublicSourceTxQueue mem c ports boots entries i q pending es met pay) (here : place < es.length)
    (v6 : ∀ e ∈ entries, e.slot = i → e.pos = place → e.occ.isV6)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q'
      (es.mapIdx fun k m => if k = place then waitingFor (.Resolving hop) m else m) met' pay) :
    PublicSourceTxQueue mem c ports boots (publicSourceWaits entries i place (.resolving hop)) i q'
      (publicPendingWaits entries i place hop pending)
      (es.mapIdx fun k m => if k = place then waitingFor (.Resolving hop) m else m) met' pay := by
  have changed : es.mapIdx (fun k m => if k = place then waitingFor (.Resolving hop) m else m) =
      es.take place ++ waitingFor (.Resolving hop) es[place] :: es.drop (place + 1) := by
    rw [← List.modify_eq_take_cons_drop here]
    exact List.ext_getElem (by simp) fun k _ _ => by simp [List.getElem_modify, eq_comm]
  have size : (es.take place).length = place := List.length_take_of_le (Nat.le_of_lt here)
  have split_ : publicOrdinaryFrom entries i 0 (es.take place ++ waitingFor (.Resolving hop) es[place] :: es.drop (place + 1)) =
      publicOrdinaryFrom entries i 0 (es.take place) ++
        (if publicSourceAt entries i place then [] else [waitingFor (.Resolving hop) es[place]]) ++
        publicOrdinaryFrom entries i (place + 1) (es.drop (place + 1)) := by
    rw [show waitingFor (.Resolving hop) es[place] :: es.drop (place + 1) =
      [waitingFor (.Resolving hop) es[place]] ++ es.drop (place + 1) from rfl, publicOrdinaryFrom_append,
      publicOrdinaryFrom_append, publicOrdinaryFrom_one, size, Nat.zero_add, List.append_assoc]
    rfl
  have was := publicOrdinaryFrom_split entries i here
  have at_ := publicSourceAt_waits entries i place (.resolving hop) i
  refine ⟨view, fun e he slot => ?_, ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    have at_ : o.slot = i := by split at slot <;> simpa using slot
    obtain ⟨m, get, entry⟩ := queue.tracked o ho at_
    by_cases this_ : o.pos = place
    · rw [ite_eq_left ⟨at_, this_⟩, PublicSourceEntry.withWait_pos]
      exact ⟨_, by rw [List.getElem?_mapIdx, get]; simp [this_, UdpLookup.native],
        entry.waiting (PublicSourceEntry.withWait_wait (v6 o ho at_ this_) _)⟩
    · rw [ite_eq_right fun h => this_ h.2]
      exact ⟨m, by rw [List.getElem?_mapIdx, get]; simp [this_], entry⟩
  · rw [publicOrdinaryFrom_congr fun j _ _ => at_ j, changed, split_, publicPendingWaits]
    have sends := queue.ordinary
    rw [was] at sends
    split
    · rename_i top; rw [ite_eq_left top] at sends; exact sends
    · rename_i top
      rw [ite_eq_right top, List.append_assoc] at sends
      obtain ⟨before, rest, first, others, rfl⟩ := UdpLayerTop.forall₂_split sends
      obtain ⟨packet, later, one, behind, rfl⟩ := List.forall₂_cons_left_iff.mp others
      rw [← publicOrdinaryFrom_take_length entries i (Nat.le_of_lt here), first.length_eq,
        List.modify_eq_take_drop, List.take_left, List.drop_left, List.append_assoc]
      exact UdpLayerTop.forall₂_append first (.cons (one.waiting (.waiting hop)) behind)
  · rw [publicOrdinaryFrom_congr fun j _ _ => at_ j, changed, split_] at hm
    have plain := queue.plain
    rw [was] at plain
    simp only [List.mem_append] at hm plain
    rcases hm with (old | here_) | old
    · exact plain m (.inl (.inl old))
    · split at here_
      · cases here_
      · rename_i top
        obtain rfl := List.mem_singleton.mp here_
        exact plain es[place] (.inl (.inr (by simp [top])))
    · exact plain m (.inr old)
  · rw [show (es.mapIdx fun k m => if k = place then waitingFor (.Resolving hop) m else m).map run = es.map run from
      List.ext_getElem (by simp) fun k _ _ => by simp only [List.getElem_map, List.getElem_mapIdx]; split <;> rfl]
    exact queue.packed

/-- The entry after the notice that the lookup `hop` failed. -/
def PublicSourceEntry.failLookup (hop : U128) (e : PublicSourceEntry) : PublicSourceEntry := e.withWait (e.wait.fail hop)

@[simp] theorem PublicSourceEntry.failLookup_occ (hop : U128) (e : PublicSourceEntry) :
    (e.failLookup hop).occ = e.occ := e.withWait_occ _

@[simp] theorem PublicSourceEntry.failLookup_slot (hop : U128) (e : PublicSourceEntry) :
    (e.failLookup hop).slot = e.slot := e.withWait_slot _

@[simp] theorem PublicSourceEntry.failLookup_pos (hop : U128) (e : PublicSourceEntry) :
    (e.failLookup hop).pos = e.pos := e.withWait_pos _

theorem PublicSourceEntry.failLookup_wait (hop : U128) (e : PublicSourceEntry) :
    (e.failLookup hop).wait = e.wait.fail hop := by cases e <;> rfl

theorem UdpLookup.native_fail (hop : U128) (l : UdpLookup) : (l.fail hop).native = failedWait hop l.native := by
  cases l with
  | none | failed => rfl
  | resolving token => by_cases this_ : token = hop <;> simp [fail, native, failedWait, this_]

/-- The queue once the lookup `hop` failed: each datagram that waited for it says so. -/
theorem PublicSourceTxQueue.failed {hop : U128}
    (queue : PublicSourceTxQueue mem c ports boots entries i q pending es met pay)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q'
      (es.map (failedV6 hop)) met' pay) :
    PublicSourceTxQueue mem c ports boots (entries.map (·.failLookup hop)) i q'
      (Udp.Host.recordResolutionFailure hop.val pending) (es.map (failedV6 hop)) met' pay := by
  have at_ := publicSourceAt_map (f := (·.failLookup hop)) (fun e => ⟨e.withWait_slot _, e.withWait_pos _⟩) entries i
  have marked := publicOrdinaryFrom_forall₂ (List.forall₂_map_right_iff.mpr
    (List.forall₂_same.mpr fun m _ => (rfl : failedV6 hop m = failedV6 hop m))) entries i 0 (es := es)
  have now : publicOrdinaryFrom (entries.map (·.failLookup hop)) i 0 (es.map (failedV6 hop)) =
      (publicOrdinaryFrom entries i 0 es).map (failedV6 hop) := by
    rw [publicOrdinaryFrom_congr fun j _ _ => at_ j]
    exact (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.mpr marked).symm
  refine ⟨view, fun e he slot => ?_, ?_, fun m hm => ?_, ?_⟩
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    obtain ⟨m, get, entry⟩ := queue.tracked o ho ((o.withWait_slot _).symm.trans slot)
    have waits := entry.waiting (w := o.wait.fail hop) (o.failLookup_wait hop)
    rw [UdpLookup.native_fail, ← entry.wait] at waits
    exact ⟨_, by rw [PublicSourceEntry.failLookup, PublicSourceEntry.withWait_pos, List.getElem?_map, get]; rfl, waits⟩
  · rw [now]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (queue.ordinary.imp fun _ _ sent =>
      sent.waiting (sent.waits.record_failure hop)))
  · rw [now] at hm
    obtain ⟨m, was, rfl⟩ := List.mem_map.mp hm
    exact queue.plain m was
  · rw [show (es.map (failedV6 hop)).map run = es.map run from by rw [List.map_map]; rfl]
    exact queue.packed

end Queue

section Head

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The table after a write that changes which datagrams wait for the layer below and the sender
selection alone. -/
theorem PublicSourceBody.with_selection {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {rows' : Rows} {deferredAt : U64} {turn chosen : Usize}
    (laws : RowsOk (uRowsPl mem))
    (b : PublicSourceBody mem c s q ups n tagged entries refusal)
    (count : (uRowsPl mem).count rows' = ok n)
    (kept : ∀ i, i.val < n.val → UdpRowKept mem s.rows rows' i) :
    PublicSourceBody mem c
      { s with rows := rows', deferred_at := deferredAt, turn := turn, chosen := chosen }
      q ups n tagged entries refusal := by
  -- A row read back is an old one, more or fewer of its datagrams waiting.
  have back : ∀ {i s1}, i.val < n.val → (uRowsPl mem).row rows' i = ok (some s1) →
      ∃ s0 d, (uRowsPl mem).row s.rows i = ok (some s0) ∧ s1 = { s0 with waiting := d } := by
    intro i s1 hi h1
    obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
    cases o with
    | none => rw [(kept i hi).1 acc.row] at h1; cases Library.ok_inj h1
    | some s0 =>
      obtain ⟨d, hd⟩ := (kept i hi).2 s0 acc.row
      exact ⟨s0, d, acc.row, Option.some.inj (Library.ok_inj (h1.symm.trans hd))⟩
  have live : ∀ {i}, i.val < n.val → (∃ s0, (uRowsPl mem).row s.rows i = ok (some s0)) →
      ∃ s1, (uRowsPl mem).row rows' i = ok (some s1) :=
    fun hi ⟨s0, h0⟩ => let ⟨_, hd⟩ := (kept _ hi).2 s0 h0; ⟨_, hd⟩
  have hKept : UdpRowsKept mem n s.rows rows' := fun i hi => ⟨(kept i hi).1, fun s0 h0 =>
    let ⟨d, hd⟩ := (kept i hi).2 s0 h0; ⟨_, hd, .waiting s0 d⟩⟩
  refine
    { b with
      count := count
      sockets := b.sockets.back
        (fun h1 => let ⟨s0, _, h0, is⟩ := back (laws.inside count h1) h1; ⟨s0, h0, by subst is; exact ⟨{}, rfl, rfl⟩⟩)
        fun {i} h1 => by
          by_cases hi : i.val < n.val
          · exact (hKept.back laws hi).1 h1
          · exact laws.past _ _ _ b.count (Nat.le_of_not_lt hi)
      ports := fun p => (b.ports p).trans ⟨?_, ?_⟩
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      boot := boot_congr b.boot rfl
        (fun i s0 hi h0 => let ⟨s1, h1, k⟩ := (hKept i hi).2 s0 h0; ⟨s1, h1, k.binding⟩)
        (fun i s1 hi h1 => let ⟨s0, h0, k⟩ := (hKept.back laws hi).2 s1 h1; ⟨s0, h0, k.binding⟩)
      present := fun t ht => let ⟨hi, old⟩ := b.present t ht; ⟨hi, live hi old⟩
      emptyRow := fun i hi h => b.emptyRow i hi ((hKept.back laws hi).1 h)
      fifo := fun i s1 hi h1 => ?_
      tagPresent := fun e he => let ⟨hi, old⟩ := b.tagPresent e he; ⟨hi, live hi old⟩ }
  · rintro ⟨i, s0, hb, rfl⟩
    obtain ⟨d, hd⟩ := (kept i hb.lt).2 s0 hb.row
    exact ⟨i, _, ⟨hb.lt, hd, hb.bound⟩, rfl⟩
  · rintro ⟨i, s1, hb, rfl⟩
    obtain ⟨s0, d, h0, rfl⟩ := back hb.lt hb.row
    exact ⟨i, s0, ⟨hb.lt, h0, hb.bound⟩, rfl⟩
  · obtain ⟨si0, _, hi0, rfl⟩ := back hi hRi
    obtain ⟨sj0, _, hj0, rfl⟩ := back hj hRj
    exact b.apart i j si0 sj0 hi hj hi0 hj0 hPi hPj hNe
  · have old := b.report
    cases refusal with
    | none => exact old
    | some r =>
      obtain ⟨err, errAt, errors, lt, rowLive⟩ := old
      exact ⟨err, errAt, errors, lt, live lt rowLive⟩
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    have old := b.fifo i s0 hi h0
    exact ⟨old.handle, RxQueue.socket old.rx rfl rfl rfl rfl, old.tx⟩

/-- The checks of one row's entries after a native check of that row at `c`. -/
theorem PublicSourceBody.row_rechecked {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (w : UdpSendRowWritten mem s s' i row row')
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row'.tx es' met' pay)
    (checked : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) es es') :
    PublicSourceBody mem c s' q ups n tagged (entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs)))
      refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  have keeps : ∀ e : PublicSourceEntry, (e.rechecked c.s4 c.s6 c.addrs).slot = e.slot := fun e => e.rechecked_slot ..
  have same_ : ∀ k, publicSourceAt (entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs))) i k =
      publicSourceAt entries i k := publicSourceAt_map (fun e => by
    unfold PublicSourceEntry.onRow; split <;> simp) entries i
  have whole := queue.recheck b.config.cfg_ok rfl b.queuedPhase view' checked
  have onRow : ∀ e ∈ entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs)), e.slot = i →
      e ∈ entries.map (·.rechecked c.s4 c.s6 c.addrs) := by
    intro e he at_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]; exact List.mem_map_of_mem ho
  refine b.write_row inside w (.refl b.agrees b.queueMap _)
    { others := publicSource_onRow_others keeps
      ordered := List.pairwise_map.mpr (b.ordered.imp fun {x y} lt at_ => ?_)
      queuedPhase := fun e he at_ => ?_
      waits := fun e he at_ some_ => ?_
      queue := ⟨es', met', pay, whole.view, fun e he at_ => whole.tracked e (onRow e he at_) at_, ?_, ?_, whole.packed⟩ }
  · rw [PublicSourceEntry.onRow_slot keeps, PublicSourceEntry.onRow_slot keeps] at at_
    have old := lt at_
    unfold PublicSourceEntry.onRow
    split <;> split <;> simpa using old
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]
    exact o.rechecked_phase b.config.cfg_ok rfl (b.queuedPhase o ho)
  · rw [publicOrdinaryFrom_congr (entries := entries.map (·.rechecked c.s4 c.s6 c.addrs)) fun j _ _ => by
      rw [same_, publicSourceAt_rechecked]]
    exact whole.ordinary
  · rw [publicOrdinaryFrom_congr (entries := entries.map (·.rechecked c.s4 c.s6 c.addrs)) fun j _ _ => by
      rw [same_, publicSourceAt_rechecked]]
    exact whole.plain
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_] at some_ ⊢
    rw [PublicSourceEntry.rechecked_occ]; exact b.waits o ho (by simpa using some_)

/-- **A datagram left the queue of row `i`**, from any place in it, and the run lost the packet it stood
for if it was an ordinary one. -/
theorem PublicSourceBody.left {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q q' : Udp.Host.RunWithResolution} {ups : List Up'} {n i place : Usize}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {es es' : List Meta} {met met' : Slice Meta} {pay pay' : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (w : UdpSendRowWritten mem s s' i row row')
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay) (here : place.val < es.length)
    (out : RemoveOut mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst row.tx es met pay place
      row'.tx es' met' pay')
    (runs : PublicSourceRunStep q q' i tagged tagged')
    (pending : pendingAtRow i tagged' = publicPendingLeft entries i place.val (pendingAtRow i tagged)) :
    PublicSourceBody mem c s' q' ups n tagged' (publicSourceLeft entries i place.val) refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  have keeps : ∀ e : PublicSourceEntry, (e.at_ (indexLeft place.val e.pos)).slot = e.slot := fun e => e.at_slot _
  refine b.write_row inside w runs
    { others := fun e other => ?_
      ordered := List.pairwise_map.mpr ((b.ordered.filter _).imp_of_mem fun {x y} hx hy lt at_ => ?_)
      queuedPhase := fun e he at_ => ?_
      waits := fun e he at_ some_ => ?_
      queue := ⟨es', met', pay', pending ▸ queue.left here out⟩ }
  · rw [mem_publicSourceLeft]
    constructor
    · rintro ⟨o, ho, _, rfl⟩
      rw [PublicSourceEntry.onRow_slot keeps] at other
      rw [PublicSourceEntry.onRow_other other]; exact ho
    · exact fun he => ⟨e, he, fun z => other z.1, (PublicSourceEntry.onRow_other other).symm⟩
  · rw [PublicSourceEntry.onRow_slot keeps, PublicSourceEntry.onRow_slot keeps] at at_
    have old := lt at_
    by_cases here : x.slot = i
    · rw [PublicSourceEntry.onRow_here here, PublicSourceEntry.onRow_here (at_ ▸ here),
        PublicSourceEntry.at_pos, PublicSourceEntry.at_pos]
      have hx := (List.mem_filter.mp hx).2
      have hy := (List.mem_filter.mp hy).2
      simp only [here, at_ ▸ here, true_and, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hx hy
      unfold indexLeft
      split <;> split <;> omega
    · rw [PublicSourceEntry.onRow_other here, PublicSourceEntry.onRow_other (at_ ▸ here)]; exact old
  · obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]
    exact PublicSourceEntry.at_phase (b.queuedPhase o ho)
  · obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_] at some_ ⊢
    rw [PublicSourceEntry.at_occ]; exact b.waits o ho (by simpa using some_)

/-- **A datagram in the queue of row `i` waits for the lookup `hop`**, whatever its place, and the packet it
stands for says so if it is an ordinary one. -/
theorem PublicSourceBody.waiting {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q q' : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {place : Nat} {hop : U128}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {es : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (w : UdpSendRowWritten mem s s' i row row')
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay) (here : place < es.length)
    (v6 : ∀ e ∈ entries, e.slot = i → e.pos = place → e.occ.isV6)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst row'.tx
      (es.mapIdx fun k m => if k = place then waitingFor (.Resolving hop) m else m) met' pay)
    (runs : PublicSourceRunStep q q' i tagged tagged')
    (pending : pendingAtRow i tagged' = publicPendingWaits entries i place hop (pendingAtRow i tagged)) :
    PublicSourceBody mem c s' q' ups n tagged' (publicSourceWaits entries i place (.resolving hop)) refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  refine b.write_row inside w runs
    { others := fun e other => ?_
      ordered := List.pairwise_map.mpr (b.ordered.imp fun {x y} lt at_ => ?_)
      queuedPhase := fun e he _ => ?_
      waits := fun e he at_ some_ => ?_
      queue := ⟨_, met', pay, pending ▸ queue.waits here v6 view'⟩ }
  · constructor
    · intro he
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      split at other <;> rename_i this_
      · exact (other (by simpa using this_.1)).elim
      · rw [ite_eq_right this_]; exact ho
    · exact fun he => List.mem_map.mpr ⟨e, he, ite_eq_right fun z => other z.1⟩
  · have at_ : x.slot = y.slot := by split at at_ <;> split at at_ <;> simpa using at_
    have := lt at_
    split <;> split <;> simpa using this
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    split
    · exact PublicSourceEntry.withWait_phase (b.queuedPhase o ho)
    · exact b.queuedPhase o ho
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    split at some_ <;> rename_i this_
    · rw [ite_eq_left this_, PublicSourceEntry.withWait_occ]; exact v6 o ho this_.1 this_.2
    · rw [ite_eq_right this_]; exact b.waits o ho some_

end Head

#print axioms PublicSourceBody.with_selection
#print axioms PublicSourceBody.row_rechecked
#print axioms PublicSourceBody.left
#print axioms PublicSourceBody.waiting

end StackGlue.Poll
