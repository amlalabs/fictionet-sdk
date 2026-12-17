import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressOrdinaryNoSendMark

/-! # An ordinary packet at the front of its row leaves it, or starts to wait

- `PublicSourceBody.ordinary_left`: the packet left its row and the run. Entries
  behind it on that row move up one place;
- `PublicSourceBody.ordinary_waits` and `.entry_waits`: the first entry stays and
  its row waits for an IPv6 lookup;
- `PublicSourceBody.with_owed`: the sender selection, the count of SENDs and the
  report the run owes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Leave

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsLv (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem pending_split {i : Usize} {packet : Udp.Host.PendingSend}
    {earlier later : List (Usize × Udp.Host.PendingSend)} (first : pendingAtRow i earlier = []) :
    pendingAtRow i (earlier ++ (i, packet) :: later) = packet :: pendingAtRow i later ∧
      pendingAtRow i (earlier ++ later) = pendingAtRow i later ∧
      ∀ j, j ≠ i → pendingAtRow j (earlier ++ (i, packet) :: later) = pendingAtRow j (earlier ++ later) := by
  unfold pendingAtRow at first ⊢
  refine ⟨?_, ?_, fun j other => ?_⟩
  · rw [List.filterMap_append, first, List.filterMap_cons]; simp
  · rw [List.filterMap_append, first, List.nil_append]
  · rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons]; simp [Ne.symm other]

theorem PublicSourceBody.ordinary_left {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {row row' : Socket U P} {m : Meta} {rest : List Meta} {met met' : Slice Meta} {pay : Slice U8}
    (b : PublicSourceBody mem c s q ups n (earlier ++ (i, packet) :: later) entries lookups refusal)
    (inside : i.val < n.val) (ordinary : publicSourceAt entries i 0 = false)
    (first : pendingAtRow i earlier = []) (w : UdpSendRowWritten mem s s' i row row') (wait : row'.wait_v6 = .None)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row.tx (m :: rest) met pay)
    (view' : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      row'.tx rest met' pay) :
    PublicSourceBody mem c s'
      { udp := { q.udp with sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken }
        pending := (earlier ++ later).map Prod.snd }
      ups n (earlier ++ later) (publicSourceLeft entries i) lookups refusal := by
  obtain ⟨es₀, met₀, pay₀, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det view queue.view
  obtain ⟨old, new, others⟩ := pending_split (packet := packet) (later := later) first
  have keeps : ∀ e : PublicSourceEntry, (e.at_ (e.pos - 1)).slot = e.slot := fun e => e.at_slot _
  have behind : ∀ e ∈ entries, e.slot = i → e.pos ≠ 0 := fun e he slot pos => by
    rw [publicSourceAt_iff.mpr ⟨e, he, slot, pos⟩] at ordinary; cases ordinary
  have ready : ∀ x ∈ pendingAtRow i later, x.resolution = .ready := fun x hx =>
    b.tailsReady i x (by rw [old, ordinary]; exact hx)
  have sends : List.Forall₂ (RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay.val)
      (publicOrdinaryFrom (publicSourceLeft entries i) i 0 rest) (pendingAtRow i (earlier ++ later)) := by
    have before := queue.ordinary
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one, ordinary, old] at before
    rw [publicOrdinaryFrom_shift (publicSourceAt_left entries i) rest 0, new]
    cases before with | cons _ tail => exact tail
  have plain : ∀ x ∈ publicOrdinaryFrom (publicSourceLeft entries i) i 0 rest, ¬ IsBootstrapMeta x := fun x hx => by
    rw [publicOrdinaryFrom_shift (publicSourceAt_left entries i) rest 0] at hx
    refine queue.plain x ?_
    rw [show m :: rest = [m] ++ rest from rfl, publicOrdinaryFrom_append]
    exact List.mem_append_right _ hx
  refine b.write_row inside w
    { host := rfl, errors := rfl, binds := rfl, agrees := rfl, queueMap := rfl
      other := fun j other => (others j other).symm
      tags := fun e he => .inl ((List.mem_append.mp he).elim (List.mem_append_left _)
        fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) }
    { others := fun e other => ?_
      ordered := List.pairwise_map.mpr ((b.ordered.filter _).imp_of_mem fun {x y} hx hy lt at_ => ?_)
      queuedPhase := fun e he at_ => ?_
      lookupsOther := fun _ _ => rfl
      lookupHead := fun some_ => ?_
      queue := ⟨rest, met', pay, view', queue.cap, fun e he at_ => ?_, sends, plain⟩
      head := fun live => ?_
      emptyReady := fun _ => wait
      tails := fun x hx => ready x (by rw [new] at hx; exact List.mem_of_mem_drop hx) }
  · rw [mem_publicSourceLeft]
    constructor
    · rintro ⟨o, ho, _, rfl⟩
      rw [PublicSourceEntry.onRow_slot keeps] at other
      rw [PublicSourceEntry.onRow_other other]; exact ho
    · exact fun he => ⟨e, he, fun z => other z.1, (PublicSourceEntry.onRow_other other).symm⟩
  · rw [PublicSourceEntry.onRow_slot keeps, PublicSourceEntry.onRow_slot keeps] at at_
    have prior := lt at_
    by_cases here : x.slot = i
    · rw [PublicSourceEntry.onRow_here here, PublicSourceEntry.onRow_here (at_ ▸ here),
        PublicSourceEntry.at_pos, PublicSourceEntry.at_pos]
      have := behind x (List.mem_of_mem_filter hx) here
      omega
    · rw [PublicSourceEntry.onRow_other here, PublicSourceEntry.onRow_other (at_ ▸ here)]; exact prior
  · obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_]
    have phase := b.queuedPhase o ho
    have far := behind o ho at_
    cases o with
    | named _ | bootstrap _ | late _ _ => exact phase
    | wildcard t =>
      obtain ⟨occ, pos, kind⟩ := t
      cases kind with
      | prepared _ => exact (far phase.1).elim
      | _ => exact phase
  · obtain ⟨e, he, slot, pos, _⟩ := b.lookupHead i some_
    exact (behind e he slot pos).elim
  · obtain ⟨o, ho, _, rfl⟩ := mem_publicSourceLeft.mp he
    rw [PublicSourceEntry.onRow_slot keeps] at at_
    rw [PublicSourceEntry.onRow_here at_, PublicSourceEntry.at_pos]
    obtain ⟨x, get, entry⟩ := queue.tracked o ho at_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (behind o ho at_)
    rw [hk, List.getElem?_cons_succ] at get
    exact ⟨x, by rw [hk]; exact get, PublicSourceEntry.at_match.mpr entry⟩
  · rw [wait]
    split
    · by_cases none_ : lookups i = .none
      · rw [none_]; rfl
      · obtain ⟨e, he, slot, pos, _⟩ := b.lookupHead i none_
        exact (behind e he slot pos).elim
    · rename_i fresh
      cases rest with
      | nil => exact (live (UScalar.eq_of_val_eq (by simpa using view'.len))).elim
      | cons x xs =>
        rw [show x :: xs = [x] ++ xs from rfl, publicOrdinaryFrom_append, publicOrdinaryFrom_one,
          ite_eq_right fresh, new] at sends
        rw [new]
        cases eq : pendingAtRow i later with
        | nil => rw [eq] at sends; cases sends
        | cons p _ => exact ⟨p, rfl, by rw [ready p (by simp [eq])]; exact .ready⟩

/-- The row of an ordinary first entry waits for `hop`, and so does its packet. -/
theorem PublicSourceBody.ordinary_waits {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {row : Socket U P}
    {hop : U64} (b : PublicSourceBody mem c s q ups n (earlier ++ (i, packet) :: later) entries lookups refusal)
    (inside : i.val < n.val) (ordinary : publicSourceAt entries i 0 = false)
    (first : pendingAtRow i earlier = []) (live : row.tx.len ≠ 0#usize)
    (w : UdpSendRowWritten mem s s' i row { row with wait_v6 := .Resolving hop }) :
    PublicSourceBody mem c s'
      { q with pending := (earlier ++ (i, udpPacketWaiting packet hop) :: later).map Prod.snd }
      ups n (earlier ++ (i, udpPacketWaiting packet hop) :: later) entries lookups refusal := by
  obtain ⟨es, met, pay, queue⟩ := (b.fifo i row inside w.read).tx
  obtain ⟨old, _, others⟩ := pending_split (packet := packet) (later := later) first
  obtain ⟨new, _, others'⟩ := pending_split (packet := udpPacketWaiting packet hop) (later := later) first
  refine b.write_row inside w
    { host := rfl, errors := rfl, binds := rfl
      agrees := ?_
      queueMap := rfl
      other := fun j other => (others' j other).trans (others j other).symm
      tags := fun e he => ?_ }
    { others := fun _ _ => Iff.rfl
      ordered := b.ordered
      queuedPhase := fun e he _ => b.queuedPhase e he
      lookupsOther := fun _ _ => rfl
      lookupHead := b.lookupHead i
      queue := ⟨es, met, pay, queue.view, queue.cap, queue.tracked, ?_, queue.plain⟩
      head := fun _ => by
        rw [ite_eq_right (by simp [ordinary]), new]; exact ⟨_, rfl, .waiting hop⟩
      emptyReady := fun empty => (live empty).elim
      tails := fun x hx => b.tailsReady i x (by rw [old, ordinary]; rw [new, ordinary] at hx; exact hx) }
  · refine Eq.trans ?_ b.agrees
    rw [← b.queueMap]
    simp [Udp.Host.PendingSend.taken]
  · rcases List.mem_append.mp he with h | h
    · exact .inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · have sends := queue.ordinary
    rw [old] at sends
    rw [new]
    generalize publicOrdinaryFrom entries i 0 es = found at sends ⊢
    cases sends with | cons top rest => exact .cons (top.with_resolution _) rest

/-- The row of the entry `e`, first on it, waits for `hop`. -/
theorem PublicSourceBody.entry_waits {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {row : Socket U P}
    {hop : U64} {e : PublicSourceEntry} (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (queued : e ∈ entries) (head : e.pos = 0) (v6 : e.occ.isV6) (live : row.tx.len ≠ 0#usize)
    (w : UdpSendRowWritten mem s s' e.slot row { row with wait_v6 := .Resolving hop }) :
    PublicSourceBody mem c s' q ups n tagged entries (lookups.set e.slot (.resolving hop)) refusal := by
  have inside := (b.present e queued).1
  have top : publicSourceAt entries e.slot 0 = true := publicSourceAt_iff.mpr ⟨e, queued, rfl, head⟩
  exact b.write_row inside w (.refl b.agrees b.queueMap _)
    { others := fun _ _ => Iff.rfl
      ordered := b.ordered
      queuedPhase := fun e he _ => b.queuedPhase e he
      lookupsOther := fun i other => Function.update_of_ne other ..
      lookupHead := fun _ => ⟨e, queued, rfl, head, v6⟩
      queue := (b.fifo _ row inside w.read).tx
      head := fun _ => by
        rw [top, show lookups.set e.slot (.resolving hop) e.slot = _ from Function.update_self ..]; rfl
      emptyReady := fun empty => (live empty).elim
      tails := b.tailsReady e.slot }

/-- The sender selection, the run's count of SENDs, and the report it owes. No
entry is in the phase that reads the selection. -/
theorem PublicSourceBody.with_owed {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (settled : entries.map (·.settled) = entries) (turn chosen at_ : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal) (atRow : err = none ∨ at_ ≠ UNFIT)
    {errors : List StackBoundary.SendRefusal} {sent : Nat} (bound : errors.length ≤ sent)
    (owed : errors = (err.map ipSendRefusalOf).toList) :
    PublicSourceBody mem c { s with turn := turn, chosen := chosen, send_error := err, send_error_at := at_ }
      { q with udp := { q.udp with host := { q.udp.host with sent := sent }, errors := errors } } ups n tagged
      entries lookups none :=
  { b with
    config := { b.config with send_error := atRow }
    report := by cases err <;> exact owed
    sentBound := bound
    fifo := fun i sock inside read => let old := b.fifo i sock inside read; ⟨old.handle, old.rx, old.tx⟩
    queuedPhase := fun e he => by
      rw [← settled] at he
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      exact o.settled_phase (b.queuedPhase o ho) }

end Leave

end StackGlue.Poll
