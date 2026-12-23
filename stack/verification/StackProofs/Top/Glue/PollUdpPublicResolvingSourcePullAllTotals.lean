import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllState
import UdpLayer.Top.AddressListReads

/-! # The totals of two runs of pulls, one after the other -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem UdpSameDatagram.refl (m : Meta) : UdpSameDatagram m m := ⟨rfl, rfl⟩

theorem UdpSameDatagram.trans {a b c : Meta} (first : UdpSameDatagram a b) (next : UdpSameDatagram b c) :
    UdpSameDatagram a c :=
  ⟨by rw [next.1, first.1], next.2.trans first.2⟩

theorem UdpSameDatagram.remote {m m' : Meta} (same_ : UdpSameDatagram m m') : m'.remote = m.remote := by rw [same_.1]

theorem UdpSameDatagram.all_refl (es : List Meta) : List.Forall₂ UdpSameDatagram es es :=
  List.forall₂_same.mpr fun m _ => .refl m

theorem UdpSameDatagram.all_trans {xs ys zs : List Meta} (first : List.Forall₂ UdpSameDatagram xs ys)
    (next : List.Forall₂ UdpSameDatagram ys zs) : List.Forall₂ UdpSameDatagram xs zs := by
  induction first generalizing zs with
  | nil => cases next; exact .nil
  | cons one _ ih => cases next with | cons two rest => exact .cons (one.trans two) (ih rest)

theorem publicSourceLeftAt_append (a b : List PublicSourcePullLeft) (i : Usize) :
    publicSourceLeftAt (a ++ b) i = publicSourceLeftAt a i ++ publicSourceLeftAt b i := List.filter_append ..

theorem publicSourceLeftCount_append (a b : List PublicSourcePullLeft) :
    publicSourceLeftCount (a ++ b) = fun i => publicSourceLeftCount a i + publicSourceLeftCount b i := by
  funext i; unfold publicSourceLeftCount; rw [publicSourceLeftAt_append, List.length_append]

@[simp] theorem publicSourceLeftCount_nil : publicSourceLeftCount [] = fun _ => 0 := rfl

theorem publicSourceLeftCount_one (d : PublicSourcePullLeft) :
    publicSourceLeftCount [d] = coldWildcardOneGone d.slot := by
  funext i
  unfold publicSourceLeftCount publicSourceLeftAt coldWildcardOneGone
  by_cases h : d.slot = i
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Which entries are left, and where, depends on their places alone. -/
theorem publicSourceAfterDrops_places (gone : Usize → Nat) (entries : List PublicSourceEntry) :
    (publicSourceAfterDrops gone entries).map (·.place) = (entries.map (·.place)).filterMap fun p =>
      if p.2 < gone p.1.slot then none else some (p.1, p.2 - gone p.1.slot) := by
  unfold publicSourceAfterDrops
  rw [List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  change Option.map _ (if e.pos < gone e.slot then none else _) = if e.pos < gone e.slot then none else _
  split
  · rfl
  · simp only [Option.map_some, PublicSourceEntry.place, PublicSourceEntry.at_occ, PublicSourceEntry.at_pos]; rfl

theorem publicSourceOccAt_places (entries : List PublicSourceEntry) (i : Usize) (k : Nat) :
    publicSourceOccAt entries i k =
      ((entries.map (·.place)).find? fun p => decide (p.1.slot = i ∧ p.2 = k)).map Prod.fst := by
  unfold publicSourceOccAt
  rw [List.find?_map, Option.map_map]; rfl

section Queues

variable {UM U P Rows Addr : Type}

theorem UdpQueuesLeft.refl (mem : memory.Memory UM U P Rows Addr) (rows : Rows) :
    UdpQueuesLeft mem rows rows fun _ => 0 :=
  ⟨fun _ none_ => none_, fun _ sock es met _ read view =>
    ⟨sock, es, met, read, view, Nat.zero_le _, UdpSameDatagram.all_refl es, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem UdpQueuesLeft.trans {mem : memory.Memory UM U P Rows Addr} {a b c : Rows} {gone later : Usize → Nat}
    (first : UdpQueuesLeft mem a b gone) (next : UdpQueuesLeft mem b c later) :
    UdpQueuesLeft mem a c fun i => gone i + later i := by
  refine ⟨fun i none_ => next.empty i (first.empty i none_), fun i sock es met pay read view => ?_⟩
  obtain ⟨sock₁, es₁, met₁, read₁, view₁, le₁, same₁, wait₁, port₁, addr₁, remote₁, boot₁, rx₁⟩ :=
    first.row i sock es met pay read view
  obtain ⟨sock₂, es₂, met₂, read₂, view₂, le₂, same₂, wait₂, port₂, addr₂, remote₂, boot₂, rx₂⟩ :=
    next.row i sock₁ es₁ met₁ pay read₁ view₁
  have len := same₁.length_eq
  rw [List.length_drop] at len
  refine ⟨sock₂, es₂, met₂, read₂, view₂, show gone i + later i ≤ _ by omega, ?_, ?_, port₂.trans port₁,
      addr₂.trans addr₁,
    remote₂.trans remote₁, boot₂.trans boot₁, rx₂.trans rx₁⟩
  · have moved := List.forall₂_drop (later i) same₁
    rw [List.drop_drop] at moved
    exact UdpSameDatagram.all_trans moved same₂
  · rw [wait₂, wait₁]
    by_cases x : gone i = 0 <;> by_cases y : later i = 0 <;> simp [x, y]

private theorem same_at {xs ys : List Meta} (all : List.Forall₂ UdpSameDatagram xs ys) {k : Nat} {m' : Meta}
    (get : ys[k]? = some m') : ∃ m, xs[k]? = some m ∧ m'.remote = m.remote := by
  induction all generalizing k with
  | nil => cases get
  | cons one _ ih =>
    cases k with
    | zero => obtain rfl := Option.some.inj get; exact ⟨_, rfl, one.remote⟩
    | succ k => exact ih get

/-- The datagram at index `k` after `gone i` left was at index `gone i + k` before, to the same
place. -/
theorem UdpQueuesLeft.queued_at {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {rows rows' : Rows}
    {gone : Usize → Nat} (left : UdpQueuesLeft mem rows rows' gone) {n : Usize}
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count rows = ok n)
    (views : ∀ i sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) → ∃ es met pay,
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    {i : Usize} {k : Nat} {m' : Meta} (queued : UdpRowEntry mem rows' i k m') :
    ∃ m, UdpRowEntry mem rows i (gone i + k) m ∧ m'.remote = m.remote := by
  obtain ⟨_, sock', es', met', pay', _, _, read', view', get⟩ := queued
  obtain ⟨old, _, access⟩ := laws.law.agree rows i
  cases old with
  | none => cases Library.ok_inj ((left.empty i access.row).symm.trans read')
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := views i sock access.row
    obtain ⟨_, es₁, met₁, read₁, view₁, _, same_, _⟩ := left.row i sock es met pay access.row view
    obtain rfl := Option.some.inj (Library.ok_inj (read₁.symm.trans read'))
    obtain ⟨rfl, _, _⟩ := view_det view₁ view'
    obtain ⟨m, was, remote⟩ := same_at same_ get
    have inside : i.val < n.val := by
      by_contra past
      cases Library.ok_inj (access.row.symm.trans (laws.past _ _ _ count (Nat.le_of_not_lt past)))
    exact ⟨m, ⟨n, sock, es, met, pay, count, inside, access.row, view, by rw [← List.getElem?_drop]; exact was⟩, remote⟩

end Queues

/-- The rows of a state read as queues. -/
theorem PublicSourceHistory.OnState.views {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {history : PublicSourceHistory} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {u : Udp UM U P Rows Addr} (at_ : history.OnState mem c₀ facts₀ n u)
    (i : Usize) (sock : Socket U P) (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock)) :
    ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx es met pay := by
  obtain ⟨_, _, _, st⟩ := at_
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.past _ _ _ st.body.count (Nat.le_of_not_lt past)))
  obtain ⟨es, met, pay, tx⟩ := (st.body.fifo i sock inside read).tx
  exact ⟨es, met, pay, tx.view⟩

theorem PublicSourcePullTotals.join {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}
    {history middle final : PublicSourceHistory} {u mid out : Udp UM U P Rows Addr}
    {answers later : List (layer.Pulled Ab)} {left lefts : List PublicSourcePullLeft}
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (at_ : history.OnState mem c₀ facts₀ n u) (first : PublicSourcePullTotals mem history u answers left middle mid)
    (next : PublicSourcePullTotals mem middle mid later lefts final out) :
    PublicSourcePullTotals mem history u (answers ++ later) (left ++ lefts) final out := by
  refine ⟨?_, ?_, fun i k d at_ => ?_, fun i k d now => ?_, ?_, ?_, fun d hd token eq => ?_, ?_, ?_⟩
  · obtain ⟨o₁, l₁, run₁, log₁, ends₁, owed₁⟩ := first.grown
    obtain ⟨o₂, l₂, run₂, log₂, ends₂, owed₂⟩ := next.grown
    refine ⟨o₁ ++ o₂, l₁ ++ l₂, by rw [run₂, run₁, List.append_assoc], by rw [log₂, log₁, List.append_assoc], ?_, ?_⟩
    · rw [PublicUdpLog.sources_append, List.filter_append, List.filterMap_append, ends₁, ends₂]
    · rw [PublicUdpLog.sources_append, List.filterMap_append, List.filterMap_append, List.append_assoc, owed₂,
        ← List.append_assoc, owed₁, List.append_assoc]
  · have a := first.reports
    have b := next.reports
    unfold udpPullReports at a b ⊢
    rw [List.filterMap_append, List.map_append, List.append_assoc, b, ← List.append_assoc, a, List.append_assoc]
  · rw [publicSourceLeftAt_append] at at_
    by_cases early : k < (publicSourceLeftAt left i).length
    · rw [List.getElem?_append_left early] at at_; exact first.order i k d at_
    · have le := Nat.le_of_not_lt early
      rw [List.getElem?_append_right le] at at_
      have occ := next.order i _ d at_
      rw [publicSourceOccAt_places, first.entries, ← publicSourceOccAt_places, publicSourceOccAt_afterDrops] at occ
      rw [occ]; congr 1
      unfold publicSourceLeftCount; omega
  · rw [publicSourceLeftAt_append] at now
    by_cases early : k < (publicSourceLeftAt left i).length
    · rw [List.getElem?_append_left early] at now; exact first.took i k d now
    · have le := Nat.le_of_not_lt early
      rw [List.getElem?_append_right le] at now
      obtain ⟨m', queued, to_⟩ := next.took i _ d now
      obtain ⟨m, was, same_⟩ := first.rows.queued_at laws (let ⟨_, _, _, st⟩ := at_; st.body.count) (at_.views laws) queued
      refine ⟨m, ?_, to_.trans same_⟩
      have eq : publicSourceLeftCount left i + (k - (publicSourceLeftAt left i).length) = k := by
        unfold publicSourceLeftCount; omega
      rwa [eq] at was
  · obtain ⟨a, reads, checked⟩ := first.checks
    obtain ⟨a', reads', checked'⟩ := next.checks
    rw [first.fields] at reads' checked'
    obtain rfl := udpReadsAs_unique reads reads'
    refine ⟨a, reads, ?_⟩
    rw [publicSourceLeftCount_append, ← publicSourceAfterDrops_add]
    exact (checked.afterDrops _).trans checked'
  · rw [next.lookups, first.lookups, publicSourceLookups_left_add, publicSourceLeftCount_append]
  · rcases List.mem_append.mp hd with hd | hd
    · exact first.tokens d hd token eq
    · have old := next.tokens d hd token eq
      cases occ : d.occ with
      | none => rw [occ] at old; exact old
      | some _ =>
        rw [occ] at old
        obtain ⟨hop, same_, was⟩ := old
        refine ⟨hop, same_, ?_⟩
        rw [first.lookups] at was
        unfold ColdWildcardLookups.left at was
        split at was
        · exact was
        · cases was
  · rw [publicSourceLeftCount_append]; exact first.rows.trans next.rows
  · have a := first.fields
    have b := next.fields
    rw [a] at b; exact b

end StackGlue.Poll
