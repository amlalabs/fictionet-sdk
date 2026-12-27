import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Sim.ResolutionHeads
import UdpLayer.Lemmas.Sim.Prepare
import RfcFormUdp.ResolutionReading

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls
set_option autoImplicit false
namespace UdpLayerTop
variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `udp_meets_rfc` relates a layer state `s`, an RFC log `l` and what
crossed `h` by, at the RFC run state `q`: the run reaches `q` from the empty
host under `facts`, the log is kept against `h`, and `s` simulates `q`. -/
structure CallRel (c : Cfg) (facts : Udp.Host.Facts) (n : Usize) (s : Udp X M P R AD)
    (l : List (Udp.Host.Ev Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : Udp.Host.Run) : Prop where
  /-- The RFC run reaches `q`. -/
  run : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
    (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q
  /-- The log is allowed and given. -/
  kept : Kept (Udp.Host.form Msg facts) Udp.Host.udpReading l h
  /-- The layer state simulates `q`. -/
  sim : Sim mem c s q (ups h) n

theorem CallRel.clear_report {c facts n s l h q}
    (i : CallRel mem c facts n s l h q) :
    CallRel mem c facts n {s with too_big := none} l h q := by
  refine ⟨i.run,i.kept,?_⟩
  cases i.sim
  constructor <;> assumption

open Udp.Host in
/-- The queue of one socket, in the order its datagrams entered UDP. -/
def pendingAtRow (i : Usize) (tagged : List (Usize × PendingSend)) : List PendingSend :=
  tagged.filterMap fun entry => if entry.1 = i then some entry.2 else none

open Udp.Host in
/-- The occurrences of a socket's queue, each changed by `f`. -/
theorem pendingAtRow_map (i : Usize) (f : PendingSend → PendingSend)
    (tagged : List (Usize × PendingSend)) :
    pendingAtRow i (tagged.map (fun entry => (entry.1, f entry.2))) =
      (pendingAtRow i tagged).map f := by
  unfold pendingAtRow
  induction tagged with
  | nil => rfl
  | cons entry rest ih =>
    by_cases selected : entry.1 = i
    · simpa [selected] using congrArg (List.cons (f entry.2)) ih
    · simpa [selected] using ih

open Udp.Host in
/-- The first packet of a socket comes from its occurrence in the tagged
history. Equal packets in other sockets cannot select that occurrence. -/
theorem pendingAtRow_head_position {i : Usize} {tagged : List (Usize × PendingSend)}
    {packet : PendingSend} (head : (pendingAtRow i tagged).head? = some packet) :
    ∃ pre post, tagged = pre ++ (i, packet) :: post ∧ pendingAtRow i pre = [] ∧
      (tagged.map Prod.snd)[pre.length]? = some packet := by
  unfold pendingAtRow at head
  rw [List.head?_filterMap, List.findSome?_eq_some_iff] at head
  obtain ⟨pre, ⟨row, entry⟩, post, split, selected, earlier⟩ := head
  dsimp only at selected
  split at selected
  · rename_i sameRow
    subst row
    cases Option.some.inj selected
    refine ⟨pre, post, split, ?_, ?_⟩
    · unfold pendingAtRow
      apply List.filterMap_eq_nil_iff.mpr
      exact earlier
    · rw [split, List.map_append, List.getElem?_append_right (by simp), List.length_map,
        Nat.sub_self]
      rfl
  · cases selected

open Udp.Host in
/-- The UDP call relation tracks the native socket of each RFC send,
including the resolution status of each socket's head. -/
structure ResolutionCallRel (c : Cfg) (facts : Facts) (n : Usize) (s : Udp X M P R AD)
    (l : List (ResolutionEvent Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : RunWithResolution) (tagged : List (Usize × PendingSend)) : Prop where
  run : Rfc.Runs (fun state : RunWithResolution =>
    facts.Coherent ∧ state = { udp := { host := { ports := [] } } }) (ResolutionEvent.step facts) l q
  kept : Kept (formWithResolution Msg facts) udpResolutionReading l h
  sim : Sim mem c s q.udp (ups h) n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  heads : ResolutionHeads mem s.rows n (fun i => (pendingAtRow i tagged).head?)
  fifo : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.udp
      (ups h) i sock ((pendingAtRow i tagged).map PendingSend.taken)
  tailsReady : ∀ i packet, packet ∈ (pendingAtRow i tagged).drop 1 → packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

/-- The public call relation includes the report-slot invariant, after any
failure refill triggered by a call has completed. -/
abbrev StableCallRel (c : Cfg) (facts : Udp.Host.Facts) (n : Usize)
    (s : Udp X M P R AD) (l : List (Udp.Host.ResolutionEvent Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : Udp.Host.RunWithResolution) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop :=
  ResolutionCallRel mem c facts n s l h q tagged ∧ q.ReportSlotSound

open Udp.Host in
theorem ResolutionCallRel.initial {c n s} {facts : Facts} (coherent : facts.Coherent)
    (sim : Sim mem c s { host := { ports := [] } } [] n)
    (ready : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.wait_v6 = .None) :
    ResolutionCallRel mem c facts n s [] [] { udp := { host := { ports := [] } } } [] := by
  have start : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step (Message := Msg) facts) [] { udp := { host := { ports := [] } } } :=
    .nil ⟨coherent, rfl⟩
  obtain ⟨g, present, _, projected⟩ := sim.rows
  have allEmpty : ∀ i < n.val, g i = [] := by
    intro i inside
    exact List.flatMap_eq_nil_iff.mp (List.perm_nil.mp projected) i (List.mem_range.mpr inside)
  refine ⟨start, ⟨⟨_, start⟩, rfl, rfl, .nil, .nil⟩, sim, rfl, rfl, ?_, ?_, ?_, ?_, fun i sock inside slot _ => ready i sock inside slot⟩
  · intro i sock inside read nonempty
    have row := present i sock inside read
    rw [allEmpty i.val inside] at row
    obtain ⟨entries, _, _, tx⟩ := row.tx
    cases tx.sends
    exact (nonempty (UScalar.eq_of_val_eq tx.view.len)).elim
  · intro i sock inside read
    simpa only [pendingAtRow, List.filterMap_nil, List.map_nil, allEmpty i.val inside, ups] using
      present i sock inside read
  · simp [pendingAtRow]
  · simp

open Udp.Host in
private def sendsAtIndex (tagged : List (Usize × PendingSend)) (i : Nat) :=
  tagged.filterMap fun entry => if entry.1.val = i then some entry.2.taken else none

open Udp.Host in
private theorem sendsAtIndex_val (tagged : List (Usize × PendingSend)) (i : Usize) :
    sendsAtIndex tagged i.val = (pendingAtRow i tagged).map PendingSend.taken := by
  induction tagged with
  | nil => rfl
  | cons packet rest ih =>
    by_cases selected : packet.1 = i
    · simp only [sendsAtIndex, pendingAtRow, List.filterMap_cons, selected, ↓reduceIte, List.map_cons]
      exact congrArg (List.cons packet.2.taken) ih
    · have distinct : packet.1.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
      simpa only [sendsAtIndex, pendingAtRow, List.filterMap_cons, selected, distinct, ↓reduceIte] using ih

open Udp.Host in
private theorem sendsAtIndex_perm (n : Nat) (tagged : List (Usize × PendingSend))
    (inside : ∀ e ∈ tagged, e.1.val < n) :
    ((List.range n).flatMap (sendsAtIndex tagged)).Perm
      (tagged.map fun entry => entry.2.taken) := by
  induction tagged with
  | nil => simp [sendsAtIndex]
  | cons entry rest ih =>
    have row : entry.1.val < n := inside entry List.mem_cons_self
    have first : sendsAtIndex (entry :: rest) entry.1.val =
        entry.2.taken :: sendsAtIndex rest entry.1.val := by
      simp [sendsAtIndex]
    refine (perm_flatMap_head (sendsAtIndex (entry :: rest)) n entry.1.val _
      (sendsAtIndex rest entry.1.val) row first).trans ?_
    apply List.Perm.cons
    have buckets : (fun i => if i = entry.1.val then sendsAtIndex rest entry.1.val
        else sendsAtIndex (entry :: rest) i) = sendsAtIndex rest := by
      funext i
      by_cases same : i = entry.1.val
      · simp [same]
      · simp [same, Ne.symm same, sendsAtIndex]
    rw [buckets]
    exact ih (fun entry member => inside entry (List.mem_cons_of_mem _ member))

/-- The native simulation can select its per-row send lists from the
tagged RFC trace. A native pop can use this witness to select the same
request even when other rows carry equivalent queue entries. -/
theorem ResolutionCallRel.row_witness {c facts n s l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged) :
    ∃ g : Nat → List Udp.Host.Taken,
      (∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken) ∧
      RowsWithSends mem c s q.udp (ups h) n g := by
  refine ⟨sendsAtIndex tagged, sendsAtIndex_val tagged, ?_, ?_, ?_⟩
  · intro i sock inside read
    rw [sendsAtIndex_val]
    exact related.fifo i sock inside read
  · intro i inside empty
    obtain ⟨_, _, absent, _⟩ := related.sim.rows
    refine ⟨?_, (absent i inside empty).2⟩
    apply List.filterMap_eq_nil_iff.mpr
    intro entry member
    by_cases same : entry.1.val = i.val
    · have row := UScalar.eq_of_val_eq same
      obtain ⟨_, sock, read⟩ := related.tagPresent entry member
      rw [row, empty] at read
      cases Library.ok_inj read
    · simp only [same, ↓reduceIte]
  · have perm := sendsAtIndex_perm n.val tagged (fun entry member => (related.tagPresent entry member).1)
    have agrees : q.pending.map Udp.Host.PendingSend.taken = q.udp.sending :=
      related.agrees
    rw [← agrees, ← related.queueMap, List.map_map]
    exact perm

theorem sim_sending_perm {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {up : List Up'} {n : Usize} {sending : _}
    (sim : Sim mem c s q up n) (perm : q.sending.Perm sending) :
    Sim mem c s { q with sending } up n := by
  refine { sim with rows := ?_ }
  obtain ⟨g, present, absent, count⟩ := sim.rows
  exact ⟨g, fun i sock inside read => row_congr (present i sock inside read) rfl rfl,
    absent, count.trans perm⟩

#print axioms CallRel.clear_report
/-- When no native socket can report a failed head, no annotated packet is
waiting to report a failure. Non-head packets are always ready. -/
theorem ResolutionCallRel.no_debt {c facts n s l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (clean : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → sock.wait_v6 ≠ .Failed) :
    ∀ packet ∈ q.pending, packet.resolution.isFailed = false := by
  intro packet present
  rw [← related.queueMap, List.mem_map] at present
  obtain ⟨⟨i, entry⟩, member, rfl⟩ := present
  obtain ⟨inside, sock, read⟩ := related.tagPresent (i, entry) member
  have queued : entry ∈ pendingAtRow i tagged := by
    apply List.mem_filterMap.mpr
    exact ⟨(i, entry), member, by simp⟩
  have fifo := related.fifo i sock inside read
  cases queue : pendingAtRow i tagged with
  | nil => simp [queue] at queued
  | cons head rest =>
    rw [queue, List.mem_cons] at queued
    rcases queued with rfl | later
    · rw [queue, List.map_cons] at fifo
      obtain ⟨_, _, _, tx⟩ := fifo.tx
      have nonempty : sock.tx.len ≠ 0#usize := by
        have length := tx.view.len.trans tx.sends.length_eq
        intro empty
        simp [empty] at length
      obtain ⟨observed, first, status⟩ := related.heads i sock inside read nonempty
      change (pendingAtRow i tagged).head? = some observed at first
      rw [queue] at first
      obtain rfl := Option.some.inj first
      have notFailed := clean i sock inside read nonempty
      generalize sock.wait_v6 = marker at status notFailed
      generalize entry.resolution = resolution at status ⊢
      cases status with
      | ready | waiting _ => rfl
      | failed _ => exact (notFailed rfl).elim
    · have ready := related.tailsReady i entry (by rw [queue]; exact later)
      rw [ready]
      rfl

#print axioms ResolutionCallRel.initial
#print axioms ResolutionCallRel.row_witness
end UdpLayerTop
