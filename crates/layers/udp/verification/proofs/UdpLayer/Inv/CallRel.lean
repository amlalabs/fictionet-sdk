import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Inv.Sim
import UdpLayer.Inv.SocketWaits
import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Top.PendingAtRow
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Inv.Ledger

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
  run : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] }, sockets := facts.sockets })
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
/-- The UDP call relation tracks the native socket of each RFC send,
including the resolution each queued datagram waits for. The log and the
history are those the ledger holds. -/
structure ResolutionCallRel (c : Cfg) {facts : Facts} (ledger : Ledger facts) (n : Usize) (s : Udp X M P R AD)
    (l : List (ResolutionEvent Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : RunWithResolution) (tagged : List (Usize × PendingSend)) : Prop where
  held : ledger.Holds l h q
  sim : Sim mem c s q.udp (ups h) n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  fifo : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.udp
      (ups h) i sock ((pendingAtRow i tagged).map PendingSend.taken)
  waits : ∀ i sock, i.val < n.val →
    mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
    SocketWaits mem sock.tx (pendingAtRow i tagged)
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some sock)

/-- The public call relation includes the report-slot invariant, after any
failure refill triggered by a call has completed. -/
abbrev StableCallRel (c : Cfg) (facts : Udp.Host.Facts) (n : Usize)
    (s : Udp X M P R AD) (l : List (Udp.Host.ResolutionEvent Msg))
    (h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr))
    (q : Udp.Host.RunWithResolution) (tagged : List (Usize × Udp.Host.PendingSend)) : Prop :=
  ResolutionCallRel mem c (.new facts) n s l h q tagged ∧ q.ReportSlotSound

variable {mem} in
/-- From the start of the host the log is kept. -/
theorem ResolutionCallRel.kept {c n s l h q tagged} {facts : Udp.Host.Facts}
    (related : ResolutionCallRel mem c (.new facts) n s l h q tagged) :
    Kept (Udp.Host.formWithResolution Msg facts) Udp.Host.udpResolutionReading l h := related.held.2

open Udp.Host in
variable {mem} in
/-- The relation, from a per-row reading of the sends that names the tagged ones. -/
theorem ResolutionCallRel.of_sends {c n s l h q tagged} {facts : Facts} {ledger : Ledger facts} {g : Nat → List Taken}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (held : ledger.Holds l h q) (sim : Sim mem c s q.udp (ups h) n)
    (agrees : q.agrees) (queueMap : tagged.map Prod.snd = q.pending) (sends : RowsWithSends mem c s q.udp (ups h) n g)
    (canonical : ∀ i : Usize, i.val < n.val → g i.val = (pendingAtRow i tagged).map PendingSend.taken)
    (within : ∀ entry ∈ tagged, entry.1.val < n.val)
    (waits : ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      SocketWaits mem sock.tx (pendingAtRow i tagged)) :
    ResolutionCallRel mem c ledger n s l h q tagged :=
  { held, sim, agrees, queueMap, waits
    fifo := fun i sock inside read => canonical i inside ▸ sends.1 i sock inside read
    tagPresent := fun entry member => by
      have inside := within entry member
      obtain ⟨slot, _, access⟩ := rows.law.agree s.rows entry.1
      cases slot with
      | some sock => exact ⟨inside, sock, access.row⟩
      | none =>
        have none_ := (canonical entry.1 inside).symm.trans (sends.2.1 entry.1 inside access.row).1
        have queued : entry.2 ∈ pendingAtRow entry.1 tagged := mem_pendingAtRow.2 member
        rw [List.map_eq_nil_iff.1 none_] at queued
        cases queued }

open Udp.Host in
variable {mem} in
/-- What each datagram waits for, after a step that rewrote socket `at_` alone. -/
theorem ResolutionCallRel.waits_at {c n s l h q tagged tagged'} {facts : Facts} {ledger : Ledger facts} {table : R} {at_ : Usize} {old new : Socket M P}
    {packets : List PendingSend} (related : ResolutionCallRel mem c ledger n s l h q tagged) (within : at_.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some old))
    (after : ∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table j =
      if j = at_ then ok (some new) else mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j)
    (queues : ∀ j, pendingAtRow j tagged' = if j = at_ then packets else pendingAtRow j tagged)
    (waits : SocketWaits mem old.tx (pendingAtRow at_ tagged) → SocketWaits mem new.tx packets) :
    ∀ i sock, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table i = ok (some sock) →
      SocketWaits mem sock.tx (pendingAtRow i tagged') := by
  intro i sock inside now
  rw [after] at now
  rw [queues]
  by_cases this_ : i = at_
  · rw [ite_eq_left this_] at now ⊢
    obtain rfl := Option.some.inj (Library.ok_inj now)
    exact waits (related.waits at_ old within read)
  · rw [ite_eq_right this_] at now ⊢
    exact related.waits i sock inside now

open Udp.Host in
theorem ResolutionCallRel.initial {c n s} {facts : Facts} (coherent : facts.Coherent)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s { host := { ports := [] }, sockets := facts.sockets } [] n) :
    ResolutionCallRel mem c (.new facts) n s [] [] { udp := { host := { ports := [] }, sockets := facts.sockets } } [] := by
  have start : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] }, sockets := facts.sockets } })
      (ResolutionEvent.step (Message := Msg) facts) [] { udp := { host := { ports := [] }, sockets := facts.sockets } } :=
    .nil ⟨coherent, rfl⟩
  obtain ⟨g, sends⟩ := sim.rows
  have allEmpty (i : Usize) (inside : i.val < n.val) : g i.val = [] :=
    List.flatMap_eq_nil_iff.mp (List.perm_nil.mp sends.2.2) i.val (List.mem_range.mpr inside)
  refine .of_sends rows ⟨start, ⟨_, start⟩, rfl, rfl, .nil, .nil⟩ sim rfl rfl sends allEmpty (by simp)
    fun i sock inside read => ?_
  exact .none_ (allEmpty i inside ▸ (sends.1 i sock inside read).tx)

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
      (sendsAtIndex rest entry.1.val) row (.of_eq first)).trans ?_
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
theorem ResolutionCallRel.row_witness {c n s l h q tagged} {facts : Udp.Host.Facts} {ledger : Ledger facts}
    (related : ResolutionCallRel mem c ledger n s l h q tagged) :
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

variable {mem} in
theorem RowsWithSends.sending_perm {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {up : List Up'} {n : Usize}
    {g : Nat → List Udp.Host.Taken} {sending : List Udp.Host.Taken}
    (sends : RowsWithSends mem c s q up n g) (perm : q.sending.Perm sending) :
    RowsWithSends mem c s { q with sending } up n g :=
  ⟨fun i sock inside read => row_congr (sends.1 i sock inside read) rfl rfl, sends.2.1, sends.2.2.trans perm⟩

variable {mem} in
theorem sim_sending_perm {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {up : List Up'} {n : Usize} {sending : List Udp.Host.Taken}
    (sim : Sim mem c s q up n) (perm : q.sending.Perm sending) :
    Sim mem c s { q with sending } up n :=
  { sim with rows := sim.rows.imp fun _ sends => RowsWithSends.sending_perm sends perm }

#print axioms CallRel.clear_report
/-- When no datagram's lookup has failed, no packet is waiting to report a
failure. -/
theorem ResolutionCallRel.no_debt {c n s l h q tagged} {facts : Udp.Host.Facts} {ledger : Ledger facts}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (clean : ∀ i sock packets, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → SocketWaits mem sock.tx packets →
      ∀ packet ∈ packets, packet.resolution.isFailed = false) :
    ∀ packet ∈ q.pending, packet.resolution.isFailed = false := by
  intro packet present
  rw [← related.queueMap, List.mem_map] at present
  obtain ⟨⟨i, _⟩, member, rfl⟩ := present
  obtain ⟨inside, sock, read⟩ := related.tagPresent _ member
  exact clean i sock _ inside read (related.waits i sock inside read) _ (mem_pendingAtRow.2 member)

#print axioms ResolutionCallRel.initial
#print axioms ResolutionCallRel.row_witness
end UdpLayerTop
