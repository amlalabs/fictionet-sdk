import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryCheckQueue
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame

/-! # The first entry of a row, when native code chooses it or takes it

- `PublicSourceBody.with_selection`: the sender selection and its deferral marks;
- `PublicSourceBody.row_rechecked`: the sources of one row checked again;
- `PublicSourceBody.entry_left`: the first entry of a row leaves it, whatever its
  kind, and the entries behind it move up one place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry with a source chosen by an earlier `prepare` forgotten. Only a
wildcard has one. -/
def PublicSourceEntry.settled : PublicSourceEntry → PublicSourceEntry
  | .wildcard t => .wildcard t.settled
  | .named t => .named t
  | .bootstrap t => .bootstrap t
  | .late occ pos => .late occ pos

/-- `e` with its index `pos`. -/
def PublicSourceEntry.at_ (e : PublicSourceEntry) (pos : Nat) : PublicSourceEntry :=
  match e with
  | .wildcard t => .wildcard { t with pos := pos }
  | .named t => .named { t with pos := pos }
  | .bootstrap t => .bootstrap { t with pos := pos }
  | .late occ _ => .late occ pos

/-- `g` on the entries of row `i`, and the others as they are. -/
def PublicSourceEntry.onRow (i : Usize) (g : PublicSourceEntry → PublicSourceEntry) (e : PublicSourceEntry) :
    PublicSourceEntry := if e.slot = i then g e else e

/-- What is queued after the first entry of row `i` left: without it, and the
entries behind it one place on. -/
def publicSourceLeft (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  (entries.filter fun e => !decide (e.slot = i ∧ e.pos = 0)).map (.onRow i fun e => e.at_ (e.pos - 1))

@[simp] theorem PublicSourceEntry.settled_occ (e : PublicSourceEntry) : e.settled.occ = e.occ := by cases e <;> rfl
@[simp] theorem PublicSourceEntry.settled_slot (e : PublicSourceEntry) : e.settled.slot = e.slot := by cases e <;> rfl
@[simp] theorem PublicSourceEntry.settled_pos (e : PublicSourceEntry) : e.settled.pos = e.pos := by cases e <;> rfl
@[simp] theorem PublicSourceEntry.at_occ (e : PublicSourceEntry) (p : Nat) : (e.at_ p).occ = e.occ := by cases e <;> rfl
@[simp] theorem PublicSourceEntry.at_slot (e : PublicSourceEntry) (p : Nat) : (e.at_ p).slot = e.slot := by
  cases e <;> rfl
@[simp] theorem PublicSourceEntry.at_pos (e : PublicSourceEntry) (p : Nat) : (e.at_ p).pos = p := by cases e <;> rfl

theorem PublicSourceEntry.at_match {e : PublicSourceEntry} {p : Nat} {pay : List U8} {m : Meta} :
    (e.at_ p).Match pay m ↔ e.Match pay m := by cases e <;> rfl

theorem PublicSourceEntry.settled_match {e : PublicSourceEntry} {pay : List U8} {m : Meta} :
    e.settled.Match pay m ↔ e.Match pay m := by
  cases e with
  | named _ | bootstrap _ | late _ _ => rfl
  | wildcard t => unfold Match settled; dsimp only; rw [t.settled_check]; rfl

/-- A settled phase does not read the sender selection or the report slot. -/
theorem PublicSourceEntry.settled_phase {e : PublicSourceEntry} {c : Cfg} {chosen chosen' : Usize}
    {err err' : Option fictionet_interface_datagrams.SendRefusal} (h : e.QueuedPhase c chosen err) :
    e.settled.QueuedPhase c chosen' err' := by
  cases e with
  | named _ | bootstrap _ | late _ _ => exact h
  | wildcard t =>
    obtain ⟨occ, pos, phase⟩ := t
    cases phase with
    | prepared _ => exact h.2.2.2.1
    | _ => exact h

@[simp] theorem PublicSourceEntry.settled_settled (e : PublicSourceEntry) : e.settled.settled = e.settled := by
  cases e with
  | named _ | bootstrap _ | late _ _ => rfl
  | wildcard t => obtain ⟨occ, pos, phase⟩ := t; cases phase <;> rfl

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

/-- An entry left on row `i` is an old one behind the first, one place on. -/
theorem mem_publicSourceLeft {entries : List PublicSourceEntry} {i : Usize} {e : PublicSourceEntry} :
    e ∈ publicSourceLeft entries i ↔ ∃ o ∈ entries, ¬ (o.slot = i ∧ o.pos = 0) ∧
      e = o.onRow i fun e => e.at_ (e.pos - 1) := by
  unfold publicSourceLeft
  simp only [List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact ⟨fun ⟨o, ⟨ho, n⟩, eq⟩ => ⟨o, ho, n, eq.symm⟩, fun ⟨o, ho, n, eq⟩ => ⟨o, ⟨ho, n⟩, eq.symm⟩⟩

theorem publicSourceAt_left (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    publicSourceAt (publicSourceLeft entries i) i k = publicSourceAt entries i (k + 1) := by
  rw [Bool.eq_iff_iff, publicSourceAt_iff, publicSourceAt_iff]
  constructor
  · rintro ⟨_, h, slot, pos⟩
    obtain ⟨o, ho, behind, rfl⟩ := mem_publicSourceLeft.mp h
    rw [PublicSourceEntry.onRow_slot (fun e => e.at_slot _)] at slot
    rw [PublicSourceEntry.onRow_here slot, PublicSourceEntry.at_pos] at pos
    have : o.pos ≠ 0 := fun z => behind ⟨slot, z⟩
    exact ⟨o, ho, slot, by omega⟩
  · rintro ⟨o, ho, slot, pos⟩
    exact ⟨_, mem_publicSourceLeft.mpr ⟨o, ho, fun z => by omega, rfl⟩,
      by rw [PublicSourceEntry.onRow_slot (fun e => e.at_slot _)]; exact slot,
      by rw [PublicSourceEntry.onRow_here slot, PublicSourceEntry.at_pos]; omega⟩

/-- Moving the indexes down by one reads the same entries one place earlier. -/
theorem publicOrdinaryFrom_shift {entries entries' : List PublicSourceEntry} {i : Usize}
    (keeps : ∀ k, publicSourceAt entries' i k = publicSourceAt entries i (k + 1)) (es : List Meta) :
    ∀ k, publicOrdinaryFrom entries' i k es = publicOrdinaryFrom entries i (k + 1) es := by
  induction es with
  | nil => intro k; rfl
  | cons m rest ih =>
    intro k
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_append,
      publicOrdinaryFrom_one, publicOrdinaryFrom_one, keeps]
    exact congrArg _ (ih (k + 1))

section Head

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem PublicSourceBody.settled {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) :
    PublicSourceBody mem c s q ups n tagged (entries.map (·.settled)) lookups refusal := by
  have at_ := publicSourceAt_map (f := (·.settled)) (fun e => ⟨e.settled_slot, e.settled_pos⟩) entries
  exact { b with
    ordered := List.pairwise_map.mpr (by simpa using b.ordered)
    queuedPhase := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; exact e.settled_phase (b.queuedPhase e he)
    present := fun e' he' => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'; rw [e.settled_slot]; exact b.present e he
    heads := fun i sock hi hR hLen => by rw [at_]; exact b.heads i sock hi hR hLen
    fifo := fun i sock hi hR => by
      obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi hR
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun e' he' slot => ?_, ?_,
        by rw [publicOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.plain⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
        rw [e.settled_slot] at slot
        obtain ⟨m, get, entry⟩ := tx.tracked e he slot
        exact ⟨m, by rw [e.settled_pos]; exact get, e.settled_match.mpr entry⟩
      · rw [publicOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.ordinary
    tailsReady := fun i p hp => b.tailsReady i p (by rwa [at_] at hp)
    lookupHead := fun i some_ => by
      obtain ⟨e, he, slot, pos, v6⟩ := b.lookupHead i some_
      exact ⟨_, List.mem_map_of_mem he, by simpa using slot, by simpa using pos, by simpa using v6⟩ }

/-- The table after a write that changes deferral marks and the sender selection
alone. -/
theorem PublicSourceBody.with_selection {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {rows' : Rows} {deferredAt : U64} {turn chosen : Usize}
    (laws : RowsOk (uRowsPl mem))
    (b : PublicSourceBody mem c s q ups n tagged (entries.map (·.settled)) lookups refusal)
    (count : (uRowsPl mem).count rows' = ok n)
    (kept : ∀ i, i.val < n.val → UdpRowKept mem s.rows rows' i) :
    PublicSourceBody mem c
      { s with rows := rows', deferred_at := deferredAt, turn := turn, chosen := chosen }
      q ups n tagged (entries.map (·.settled)) lookups refusal := by
  -- A row read back is an old one with some deferral mark.
  have back : ∀ {i s1}, i.val < n.val → (uRowsPl mem).row rows' i = ok (some s1) →
      ∃ s0 d, (uRowsPl mem).row s.rows i = ok (some s0) ∧ s1 = { s0 with deferred := d } := by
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
    let ⟨d, hd⟩ := (kept i hi).2 s0 h0; ⟨_, hd, .deferral s0 d⟩⟩
  refine
    { b with
      count := count
      slots := (udpSlotCount_replace (uRowsPl mem) b.count count fun i hi =>
        ⟨fun ⟨_, h1⟩ => let ⟨s0, _, h0, _⟩ := back hi h1; ⟨s0, h0⟩, live hi⟩).trans b.slots
      ports := fun p => (b.ports p).trans ⟨?_, ?_⟩
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => ?_
      report := ?_
      boot := boot_congr b.boot rfl
        (fun i s0 hi h0 => let ⟨s1, h1, k⟩ := (hKept i hi).2 s0 h0; ⟨s1, h1, k.binding⟩)
        (fun i s1 hi h1 => let ⟨s0, h0, k⟩ := (hKept.back laws hi).2 s1 h1; ⟨s0, h0, k.binding⟩)
      queuedPhase := fun t' ht' => ?_
      present := fun t ht => let ⟨hi, old⟩ := b.present t ht; ⟨hi, live hi old⟩
      heads := fun i s1 hi h1 hLen => ?_
      emptyRow := fun i hi h => b.emptyRow i hi ((hKept.back laws hi).1 h)
      fifo := fun i s1 hi h1 => ?_
      tagPresent := fun e he => let ⟨hi, old⟩ := b.tagPresent e he; ⟨hi, live hi old⟩
      emptyReady := fun i s1 hi h1 hEmpty => ?_ }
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
  · have old := b.queuedPhase t' ht'
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ht'
    cases e with
    | named _ | bootstrap _ | late _ _ => exact old
    | wildcard t => obtain ⟨occ, pos, phase⟩ := t; cases phase <;> exact old
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    exact b.heads i s0 hi h0 hLen
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    have old := b.fifo i s0 hi h0
    exact ⟨old.handle, RxQueue.socket old.rx rfl rfl rfl rfl, old.tx⟩
  · obtain ⟨s0, _, h0, rfl⟩ := back hi h1
    exact b.emptyReady i s0 hi h0 hEmpty

/-- The checks of one row's entries after a native check of that row at `c`. -/
theorem PublicSourceBody.row_rechecked {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {es es' : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (inside : i.val < n.val)
    (w : UdpSendRowWritten mem s s' i row row') (wait : row'.wait_v6 = row.wait_v6)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx es met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row'.tx es' met' pay)
    (checked : List.Forall₂ (QueueRechecked c.s4 c.s6 c.addrs) es es') :
    PublicSourceBody mem c s' q ups n tagged (entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs))) lookups
      refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  have keeps : ∀ e : PublicSourceEntry, (e.rechecked c.s4 c.s6 c.addrs).slot = e.slot := fun e => e.rechecked_slot ..
  have same_ : ∀ k, publicSourceAt (entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs))) i k =
      publicSourceAt entries i k := publicSourceAt_map (fun e => by
    unfold PublicSourceEntry.onRow; split <;> simp) entries i
  have whole := queue.recheck b.config.cfg_ok rfl rfl b.queuedPhase view' checked
  have onRow : ∀ e ∈ entries.map (.onRow i (·.rechecked c.s4 c.s6 c.addrs)), e.slot = i →
      e ∈ entries.map (·.rechecked c.s4 c.s6 c.addrs) := by
    intro e he at_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]; exact List.mem_map_of_mem ho
  have length : row'.tx.len = row.tx.len := by
    apply UScalar.eq_of_val_eq
    rw [view'.len, view.len, checked.length_eq]
  refine b.write_row inside w (.refl b.agrees b.queueMap _)
    { others := publicSource_onRow_others keeps
      ordered := List.pairwise_map.mpr (b.ordered.imp fun {x y} lt at_ => ?_)
      queuedPhase := fun e he at_ => ?_
      lookupsOther := fun _ _ => rfl
      lookupHead := fun some_ => ?_
      queue := ⟨es', met', pay, whole.view, whole.cap, fun e he at_ => whole.tracked e (onRow e he at_) at_, ?_, ?_⟩
      head := fun live => by rw [same_, wait]; exact b.heads i row inside w.read (length ▸ live)
      emptyReady := fun empty => by rw [wait]; exact b.emptyReady i row inside w.read (length ▸ empty)
      tails := fun x hx => b.tailsReady i x (by rwa [same_] at hx) }
  · rw [PublicSourceEntry.onRow_slot keeps, PublicSourceEntry.onRow_slot keeps] at at_
    have old := lt at_
    unfold PublicSourceEntry.onRow
    split <;> split <;> simpa using old
  · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]
    exact o.rechecked_phase b.config.cfg_ok rfl (b.queuedPhase o ho)
  · obtain ⟨o, ho, at_, pos, v6⟩ := b.lookupHead i some_
    exact ⟨_, List.mem_map_of_mem ho, by rw [PublicSourceEntry.onRow_slot keeps]; exact at_,
      by rw [PublicSourceEntry.onRow_here at_]; simpa using pos,
      by rw [PublicSourceEntry.onRow_here at_]; simpa using v6⟩
  · rw [publicOrdinaryFrom_congr (entries := entries.map (·.rechecked c.s4 c.s6 c.addrs)) fun j _ _ => by
      rw [same_, publicSourceAt_rechecked]]
    exact whole.ordinary
  · rw [publicOrdinaryFrom_congr (entries := entries.map (·.rechecked c.s4 c.s6 c.addrs)) fun j _ _ => by
      rw [same_, publicSourceAt_rechecked]]
    exact whole.plain

/-- The first entry of row `i`, one of `entries`, left the row with its lookup. -/
theorem PublicSourceBody.entry_left {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {m : Meta} {rest : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (inside : i.val < n.val)
    (top : publicSourceAt entries i 0 = true)
    (w : UdpSendRowWritten mem s s' i row row') (wait : row'.wait_v6 = .None)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx (m :: rest) met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row'.tx rest met' pay) :
    PublicSourceBody mem c s' q ups n tagged (publicSourceLeft entries i) (lookups.set i .none) refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  have keeps : ∀ e : PublicSourceEntry, (e.at_ (e.pos - 1)).slot = e.slot := fun e => e.at_slot _
  have ready : ∀ x ∈ pendingAtRow i tagged, x.resolution = .ready := fun x hx =>
    b.tailsReady i x (by rw [top]; exact hx)
  have sends : List.Forall₂ (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val)
      (publicOrdinaryFrom (publicSourceLeft entries i) i 0 rest) (pendingAtRow i tagged) := by
    have old := queue.ordinary
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one, top] at old
    rw [publicOrdinaryFrom_shift (publicSourceAt_left entries i) rest 0]
    exact old
  have plain : ∀ x ∈ publicOrdinaryFrom (publicSourceLeft entries i) i 0 rest, ¬ IsBootstrapMeta x := fun x hx => by
    rw [publicOrdinaryFrom_shift (publicSourceAt_left entries i) rest 0] at hx
    refine queue.plain x ?_
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append]
    exact List.mem_append_right _ hx
  refine b.write_row inside w (.refl b.agrees b.queueMap _)
    { others := fun e other => ?_
      ordered := List.pairwise_map.mpr ((b.ordered.filter _).imp_of_mem fun {x y} hx hy lt at_ => ?_)
      queuedPhase := fun e he at_ => ?_
      lookupsOther := fun j other => Function.update_of_ne other _ _
      lookupHead := fun some_ => (some_ (Function.update_self ..)).elim
      queue := ⟨rest, met', pay, view', queue.cap, fun e he at_ => ?_, sends, plain⟩
      head := fun live => ?_
      emptyReady := fun _ => wait
      tails := fun x hx => ready x (List.mem_of_mem_drop hx) }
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
      have := (List.mem_filter.mp hx).2
      simp only [here, true_and, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
      omega
    · rw [PublicSourceEntry.onRow_other here, PublicSourceEntry.onRow_other (at_ ▸ here)]; exact old
  · obtain ⟨o, ho, behind, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]
    have old := b.queuedPhase o ho
    cases o with
    | named _ | bootstrap _ | late _ _ => exact old
    | wildcard t =>
      obtain ⟨occ, pos, phase⟩ := t
      cases phase with
      | prepared _ => exact (behind ⟨at_, old.1⟩).elim
      | _ => exact old
  · obtain ⟨o, ho, behind, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_, PublicSourceEntry.at_pos]
    obtain ⟨x, get, entry⟩ := queue.tracked o ho at_
    have pos : o.pos ≠ 0 := fun z => behind ⟨at_, z⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos
    rw [hk, List.getElem?_cons_succ] at get
    exact ⟨x, by rw [hk]; exact get, PublicSourceEntry.at_match.mpr entry⟩
  · rw [show lookups.set i .none i = .none from Function.update_self .., wait]
    split
    · rfl
    · rename_i fresh
      -- The first entry left is ordinary, so a ready packet stands for it.
      cases rest with
      | nil => exact (live (UScalar.eq_of_val_eq (by simpa using view'.len))).elim
      | cons x xs =>
        rw [show x :: xs = [x] ++ xs from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one,
          ite_eq_right fresh] at sends
        cases eq : pendingAtRow i tagged with
        | nil => rw [eq] at sends; cases sends
        | cons p _ => exact ⟨p, rfl, by rw [ready p (by simp [eq])]; exact .ready⟩

end Head

#print axioms PublicSourceBody.with_selection
#print axioms PublicSourceBody.row_rechecked
#print axioms PublicSourceBody.entry_left

end StackGlue.Poll
