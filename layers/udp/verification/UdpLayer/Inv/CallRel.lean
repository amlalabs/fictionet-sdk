import UdpLayer.Inv.Sim
import UdpLayer.Lemmas.Sim.ResolutionHeads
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
      (ups h) i sock ((pendingAtRow i tagged).map PendingSend.requestAndSource)
  tailsReady : ∀ i packet, packet ∈ (pendingAtRow i tagged).drop 1 → packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows entry.1 = ok (some sock)

open Udp.Host in
theorem ResolutionCallRel.initial {c n s} {facts : Facts} (coherent : facts.Coherent)
    (sim : Sim mem c s { host := { ports := [] } } [] n) :
    ResolutionCallRel mem c facts n s [] [] { udp := { host := { ports := [] } } } [] := by
  have start : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step (Message := Msg) facts) [] { udp := { host := { ports := [] } } } :=
    .nil ⟨coherent, rfl⟩
  obtain ⟨g, present, _, projected⟩ := sim.rows
  have allEmpty : ∀ i < n.val, g i = [] := by
    intro i inside
    exact List.flatMap_eq_nil_iff.mp (List.perm_nil.mp projected) i (List.mem_range.mpr inside)
  refine ⟨start, ⟨⟨_, start⟩, rfl, rfl, .nil, .nil⟩, sim, rfl, rfl, ?_, ?_, ?_, ?_⟩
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

#print axioms CallRel.clear_report
#print axioms ResolutionCallRel.initial
end UdpLayerTop
