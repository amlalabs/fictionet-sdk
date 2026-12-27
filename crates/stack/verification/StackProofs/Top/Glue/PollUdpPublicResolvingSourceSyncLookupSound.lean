import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingRefill
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupHead
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront

/-! # No failed lookup on the rows, none in the run and none in the history -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Sound

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- With no failed lookup left, neither the run nor the history owes one. -/
theorem PublicSourceDraining.sound {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries lookups)
    (clean : NoFailedLookupBelow mem u.rows n.val) :
    q.res.ReportSlotSound ∧ ∀ i hop, lookups i ≠ .failed hop := by
  have b := st.body
  -- A row one of `tagged` or `entries` names is not empty.
  constructor
  · intro _ packet queued
    rw [← b.queueMap] at queued
    obtain ⟨⟨i, p⟩, he, rfl⟩ := List.mem_map.mp queued
    obtain ⟨inside, sock, read⟩ := b.tagPresent _ he
    have member : p ∈ pendingAtRow i tagged := List.mem_filterMap.mpr ⟨(i, p), he, by simp⟩
    have tails := b.tailsReady i p
    cases front : publicSourceAt entries i 0 with
    | true => rw [tails (by rw [front]; exact member)]; rfl
    | false =>
      rw [front] at tails
      have live : sock.tx.len ≠ 0#usize := fun empty => by
        obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
        have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, empty]; rfl)
        subst none_
        have := queue.ordinary
        rw [List.forall₂_nil_left_iff.mp this] at member
        cases member
      have head := b.heads i sock inside read live
      rw [ite_eq_right (by simp [front])] at head
      obtain ⟨p₀, first, status⟩ := head
      cases pend : pendingAtRow i tagged with
      | nil => rw [pend] at member; cases member
      | cons p₁ ps =>
        rw [pend] at first member tails
        obtain rfl := Option.some.inj first
        rcases List.mem_cons.mp member with rfl | tail
        · have wait := clean i sock inside read live
          dsimp only
          generalize sock.wait_v6 = w at status wait
          generalize p.resolution = r at status
          cases status with
          | failed _ => exact (wait rfl).elim
          | _ => rfl
        · rw [tails (by simpa using tail)]; rfl
  · intro i hop failed
    obtain ⟨e, he, slot, pos, _⟩ := b.lookupHead i (by rw [failed]; exact fun no => nomatch no)
    subst slot
    obtain ⟨inside, sock, read⟩ := b.present e he
    obtain ⟨es, met, pay, queue⟩ := (b.fifo _ sock inside read).tx
    obtain ⟨m, get, _⟩ := queue.tracked e he rfl
    have live : sock.tx.len ≠ 0#usize := fun empty => by
      have none_ : es = [] := List.eq_nil_of_length_eq_zero (by rw [← queue.view.len, empty]; rfl)
      rw [none_] at get; cases get
    have head := b.heads _ sock inside read live
    rw [publicSourceAt_iff.mpr ⟨e, he, rfl, pos⟩, failed] at head
    exact clean _ sock inside read live head

/-- With no report owed no first entry of a row has a failed lookup. -/
theorem PublicSourceState.none_failed {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (free : u.send_error = none) :
    NoFailedLookupBelow mem u.rows n.val := by
  intro i sock inside read live failed
  have head := st.body.heads i sock inside read live
  split at head
  · rw [failed] at head
    obtain ⟨hop, lost⟩ := ColdWildcardLookup.native_failed head.symm
    exact st.lookupSound free i hop lost
  · obtain ⟨packet, first, status⟩ := head
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    have member : packet ∈ q.res.pending := by
      rw [← st.body.queueMap]
      obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (Option.mem_def.mpr first))
      split at eq
      · obtain rfl := Option.some.inj eq; exact List.mem_map_of_mem he
      · cases eq
    have sound := st.slotSound free (st.body.free free).2 packet member
    rw [debt] at sound; cases sound

end Sound

end StackGlue.Poll
