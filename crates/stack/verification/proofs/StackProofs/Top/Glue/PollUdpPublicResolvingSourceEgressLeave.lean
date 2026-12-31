import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove

/-! # The run when a datagram leaves its row, or starts to wait

- `PublicSourceRunStep.left`: the run without the ordinary packet that left;
- `PublicSourceRunStep.waiting`: the run whose packet waits for an IPv6 lookup;
- `publicPending_entry`: for one of `entries` the run is the same;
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

/-- Row `i`'s packets in `tagged`, one of which is `packet`. -/
private theorem pending_split {i : Usize} {packet : Udp.Host.PendingSend}
    {earlier later : List (Usize × Udp.Host.PendingSend)} :
    pendingAtRow i (earlier ++ (i, packet) :: later) = pendingAtRow i earlier ++ packet :: pendingAtRow i later ∧
      pendingAtRow i (earlier ++ later) = pendingAtRow i earlier ++ pendingAtRow i later ∧
      ∀ j, j ≠ i → pendingAtRow j (earlier ++ (i, packet) :: later) = pendingAtRow j (earlier ++ later) := by
  unfold pendingAtRow
  refine ⟨?_, List.filterMap_append, fun j other => ?_⟩
  · rw [List.filterMap_append, List.filterMap_cons]; simp
  · rw [List.filterMap_append, List.filterMap_append, List.filterMap_cons]; simp [Ne.symm other]

/-- The run without the ordinary packet that stands for the datagram at index `k` of row `i`. -/
theorem PublicSourceRunStep.left {q : Udp.Host.RunWithResolution} {entries : List PublicSourceEntry} {i : Usize}
    {k : Nat} {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    (ordinary : publicSourceAt entries i k = false)
    (place : (pendingAtRow i earlier).length = publicOrdinaryBefore entries i k) :
    PublicSourceRunStep q
        { udp := { q.udp with sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken }
          pending := (earlier ++ later).map Prod.snd } i (earlier ++ (i, packet) :: later) (earlier ++ later) ∧
      pendingAtRow i (earlier ++ later) =
        publicPendingLeft entries i k (pendingAtRow i (earlier ++ (i, packet) :: later)) := by
  obtain ⟨old, new, others⟩ := pending_split (i := i) (packet := packet) (earlier := earlier) (later := later)
  refine ⟨{ host := rfl, errors := rfl, binds := rfl, sockets := rfl, agrees := rfl, queueMap := rfl
            other := fun j other => (others j other).symm
            tags := fun e he => .inl ((List.mem_append.mp he).elim (List.mem_append_left _)
              fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)) }, ?_⟩
  rw [publicPendingLeft, ite_eq_right (by simp [ordinary]), old, new, ← place,
    List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The run whose ordinary packet for the datagram at index `k` of row `i` waits for `hop`. -/
theorem PublicSourceRunStep.waiting {q : Udp.Host.RunWithResolution} {entries : List PublicSourceEntry} {i : Usize}
    {k : Nat} {earlier later : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend}
    {hop : U128} (agrees : q.agrees) (queueMap : (earlier ++ (i, packet) :: later).map Prod.snd = q.pending)
    (ordinary : publicSourceAt entries i k = false)
    (place : (pendingAtRow i earlier).length = publicOrdinaryBefore entries i k) :
    PublicSourceRunStep q
        { q with pending := (earlier ++ (i, udpPacketWaiting packet hop) :: later).map Prod.snd } i
        (earlier ++ (i, packet) :: later) (earlier ++ (i, udpPacketWaiting packet hop) :: later) ∧
      pendingAtRow i (earlier ++ (i, udpPacketWaiting packet hop) :: later) =
        publicPendingWaits entries i k hop (pendingAtRow i (earlier ++ (i, packet) :: later)) := by
  obtain ⟨old, _, others⟩ := pending_split (i := i) (packet := packet) (earlier := earlier) (later := later)
  obtain ⟨new, _, others'⟩ := pending_split (i := i) (packet := udpPacketWaiting packet hop) (earlier := earlier)
    (later := later)
  refine ⟨{ host := rfl, errors := rfl, binds := rfl, sockets := rfl
            agrees := ?_
            queueMap := rfl
            other := fun j other => (others' j other).trans (others j other).symm
            tags := fun e he => ?_ }, ?_⟩
  · refine Eq.trans ?_ agrees
    rw [← queueMap]
    simp [Udp.Host.PendingSend.taken]
  · rcases List.mem_append.mp he with h | h
    · exact .inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · rw [publicPendingWaits, ite_eq_right (by simp [ordinary]), old, new, ← place,
      List.modify_eq_take_drop, List.take_left, List.drop_left]
    rfl

/-- One of `entries` left its row or waits: the ordinary packets are the same. -/
theorem publicPending_entry {entries : List PublicSourceEntry} {i : Usize} {k : Nat}
    (pending : List Udp.Host.PendingSend) (one : publicSourceAt entries i k = true) :
    publicPendingLeft entries i k pending = pending ∧
      ∀ hop, publicPendingWaits entries i k hop pending = pending :=
  ⟨ite_eq_left one, fun _ => ite_eq_left one⟩

/-- The sender selection, the run's count of SENDs, and the report it owes. -/
theorem PublicSourceBody.with_owed {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal)
    (turn chosen at_ : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal)
    {errors : List StackBoundary.SendRefusal} {sent : Nat} (bound : errors.length ≤ sent)
    (owed : errors = (err.map ipSendRefusalOf).toList) :
    PublicSourceBody mem c { s with turn := turn, chosen := chosen, send_error := err, send_error_at := at_ }
      { q with udp := { q.udp with host := { q.udp.host with sent := sent }, errors := errors } } ups n tagged
      entries none :=
  { b with
    config := b.config
    report := by cases err <;> exact owed
    sentBound := bound
    fifo := fun i sock inside read => let old := b.fifo i sock inside read; ⟨old.handle, old.rx, old.tx⟩ }

end Leave

end StackGlue.Poll
