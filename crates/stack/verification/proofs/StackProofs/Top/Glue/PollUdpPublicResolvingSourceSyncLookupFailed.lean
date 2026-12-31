import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpEgressRuns
import UdpLayer.Top.LookupFailed
import UdpLayer.Top.SocketsKept

/-! # The notice that an IPv6 lookup failed

`failed_v6` marks every datagram that waits for the token, at any place in its queue. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
private abbrev uRowsFk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Only the waits change in the table and only the resolutions in the run. -/
theorem PublicSourceBody.mark_failed {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c : Cfg}
    {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {token : U128}
    {after : Rows} (b : PublicSourceBody mem c s q ups n tagged entries refusal)
    (all : EachSocket mem (LookupFailed mem token) s.rows after n) :
    PublicSourceBody mem c { s with rows := after }
      { q with pending := Udp.Host.recordResolutionFailure token.val q.pending } ups n
      (tagged.map (pendingAfterFailedV6 token)) (entries.map (·.failLookup token)) refusal := by
  have agrees : (Udp.Host.recordResolutionFailure token.val q.pending).map Udp.Host.PendingSend.taken =
      q.udp.sending := (Udp.Host.ResolutionStep.failed q.pending token.val).keeps_taken.trans b.agrees
  have queueMap : (tagged.map (pendingAfterFailedV6 token)).map Prod.snd =
      Udp.Host.recordResolutionFailure token.val q.pending := by
    rw [← b.queueMap]
    simp only [Udp.Host.recordResolutionFailure, List.map_map, Function.comp_def]
  have atRow : ∀ i, pendingAtRow i (tagged.map (pendingAfterFailedV6 token)) =
      Udp.Host.recordResolutionFailure token.val (pendingAtRow i tagged) := fun i =>
    pendingAtRow_map i (fun packet : Udp.Host.PendingSend =>
      { packet with resolution := packet.resolution.recordFailure token.val }) tagged
  have back : ∀ {i : Usize} {new}, i.val < n.val → (uRowsFk mem).row after i = ok (some new) →
      ∃ old tx, (uRowsFk mem).row s.rows i = ok (some old) ∧ new = { old with tx } := fun inside read =>
    let ⟨old, was, failed⟩ := all.back inside read; ⟨old, _, was, failed.others⟩
  have fwd : ∀ {i : Usize} {old}, i.val < n.val → (uRowsFk mem).row s.rows i = ok (some old) →
      ∃ tx, (uRowsFk mem).row after i = ok (some { old with tx }) := fun inside read =>
    let ⟨_, now, failed⟩ := all.forward inside read; ⟨_, failed.others ▸ now⟩
  have live : ∀ {i : Usize}, i.val < n.val → (∃ sock, (uRowsFk mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsFk mem).row after i = ok (some sock) := fun inside ⟨_, read⟩ =>
    let ⟨_, now⟩ := fwd inside read; ⟨_, now⟩
  have present : ∀ e ∈ tagged.map (pendingAfterFailedV6 token), e.1.val < n.val ∧
      ∃ sock, (uRowsFk mem).row after e.1 = ok (some sock) := by
    intro e member
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    obtain ⟨inside, was⟩ := b.tagPresent old here
    exact ⟨inside, live inside was⟩
  exact { b with
    count := all.count.trans b.count
    sockets := b.sockets.back (fun now => by
      obtain ⟨old, was, failed⟩ := all.back ((udpRowsOkOfLawful storage.rows).inside (all.count.trans b.count) now) now
      exact ⟨old, was, failed.memory (.of_chain storage.metas), by rw [failed.others], by rw [failed.others]; rfl⟩)
      fun {i} now => by
        by_cases inside : i.val < n.val
        · rcases all.row i inside with ⟨none_, _⟩ | ⟨_, _, _, some_, _⟩
          · exact none_
          · cases Library.ok_inj (now.symm.trans some_)
        · exact (udpRowsOkOfLawful storage.rows).past _ _ _ b.count (Nat.le_of_not_lt inside)
    ports := fun p => (b.ports p).trans
      ⟨fun ⟨i, sock, at_, eq⟩ => let ⟨_, now⟩ := fwd at_.lt at_.row; ⟨i, _, ⟨at_.lt, now, at_.bound⟩, eq⟩,
        fun ⟨i, sock, at_, eq⟩ => by
          obtain ⟨old, _, here, rfl⟩ := back at_.lt at_.row
          exact ⟨i, old, ⟨at_.lt, here, at_.bound⟩, eq⟩⟩
    apart := fun i j si sj hi hj ri rj pi pj ne => by
      obtain ⟨oi, _, hereI, rfl⟩ := back hi ri
      obtain ⟨oj, _, hereJ, rfl⟩ := back hj rj
      exact b.apart i j oi oj hi hj hereI hereJ pi pj ne
    report := by
      have old := b.report
      cases refusal with
      | none => exact old
      | some r => obtain ⟨err, errAt, errors, lt, row⟩ := old; exact ⟨err, errAt, errors, lt, live lt row⟩
    perm := by
      have sorted := flatMap_filterMap_perm_map (n := n) fun e he => (present e he).1
      rw [queueMap, agrees] at sorted; exact sorted
    boot := boot_congr b.boot rfl
      (fun i sock inside read => let ⟨_, now⟩ := fwd inside read; ⟨_, now, ⟨rfl, rfl, rfl, rfl⟩⟩)
      (fun i sock inside read => let ⟨old, _, here, eq⟩ := back inside read
        ⟨old, here, by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
    agrees := agrees
    queueMap := queueMap
    ordered := List.pairwise_map.mpr (by simpa using b.ordered)
    queuedPhase := fun e he => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he; exact PublicSourceEntry.withWait_phase (b.queuedPhase o ho)
    present := fun e he => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      obtain ⟨inside, was⟩ := b.present o ho
      simpa using ⟨inside, live inside was⟩
    emptyRow := fun i inside read => by
      obtain ⟨none_, handle⟩ := b.emptyRow i inside (all.empty inside read)
      exact ⟨by rw [atRow, none_]; rfl, handle⟩
    fifo := fun i sock inside read => by
      obtain ⟨old, here, failed⟩ := all.back inside read
      obtain ⟨handle, rx, es, met, pay, queue⟩ := b.fifo i old inside here
      obtain ⟨_, view⟩ := failed.view (.of_chain storage.metas) queue.view
      refine ⟨by rw [failed.others]; exact handle, ?_, _, _, pay, by rw [atRow]; exact queue.failed view⟩
      rw [failed.others]; exact RxQueue.socket rx rfl rfl rfl rfl
    tagPresent := present
    waits := fun e he some_ => by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he
      rw [PublicSourceEntry.failLookup_wait] at some_
      simpa using b.waits o ho fun none_ => some_ (by rw [none_]; rfl) }

end StackGlue.Poll
