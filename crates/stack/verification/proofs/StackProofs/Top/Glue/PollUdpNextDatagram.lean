import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Top.PullSelect
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import UdpLayer.Top.NextAt
import UdpLayer.Top.NextLeft

/-! # The datagram a row sends next

`UdpNextAt` names it: the one behind those that wait for the layer below. What is queued after it left its
row, waits for a lookup, or was put off:
- `PublicSourceBody.next_left`, `PublicSourceState.entry_left`, `PublicSourceState.entry_dropped`;
- `PublicSourceBody.next_waits`, `PublicSourceState.deferred`;
- `PublicSourceState.row_rechecked`: the sources of one row checked again. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Next

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A row with a datagram that does not wait sends one next. -/
theorem PublicSourceBody.sends {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (queued : QueuedAt mem s.rows n i) :
    ∃ k, UdpSendsAt mem s i k := by
  exact queued.sends fun sock read =>
    let ⟨es, met, pay, queue⟩ := (b.fifo i sock queued.below read).tx
    ⟨es, met, pay, queue.view⟩

/-- It left its queue. The run lost the packet it stood for, if it is an ordinary one. -/
theorem PublicSourceBody.next_left {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c : Cfg}
    {s s' : UdpState} {q q' : Udp.Host.RunWithResolution} {ups : List Up'} {n i : Usize} {k : Nat}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : i.val < n.val)
    (sends : UdpSendsAt mem s i k) (left_ : ∃ sock tx, NextLeft mem s s' i sock tx)
    (runs : PublicSourceRunStep q q' i tagged tagged')
    (pending : pendingAtRow i tagged' = publicPendingLeft entries i k (pendingAtRow i tagged)) :
    PublicSourceBody mem c s' q' ups n tagged' (publicSourceLeft entries i k) refusal := by
  obtain ⟨_, _, _, _, _, next⟩ := sends
  obtain ⟨_, _, left_⟩ := left_
  obtain rfl := Option.some.inj (Library.ok_inj (left_.row.read.symm.trans next.read))
  have here := (List.getElem?_eq_some_iff.1 next.place).1
  obtain ⟨_, _, _, out⟩ := left_.removed (.of_chain storage.metas) (.of_chain storage.payload) next.view here
  rw [← next.waiting] at pending ⊢
  exact b.left inside (.of_tx left_.row
    (.of_reads next.view.hmeta next.view.hpay out.view.hmeta out.view.hpay out.places out.size)) next.view here out runs pending

theorem UdpTableChecksTrue.next_left {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s s' : UdpState} {i : Usize}
    (checks : UdpTableChecksTrue mem c s) (left_ : ∃ sock tx, NextLeft mem s s' i sock tx) :
    UdpTableChecksTrue mem c s' :=
  let ⟨_, _, gone⟩ := left_
  checks.queue_written gone.row

/-- It waits for the lookup `hop`, and the packet it stands for says so if it is an ordinary one. -/
theorem PublicSourceBody.next_waits {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c : Cfg}
    {s s' : UdpState} {q q' : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {k : Nat} {hop : U128}
    {tagged tagged' : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) (inside : s.chosen.val < n.val)
    (sends : UdpSendsAt mem s s.chosen k) (v6 : ∀ e ∈ entries, e.slot = s.chosen → e.pos = k → e.occ.isV6)
    (run : udpWaitingV6 mem s hop = ok s') (runs : PublicSourceRunStep q q' s.chosen tagged tagged')
    (pending : pendingAtRow s.chosen tagged' = publicPendingWaits entries s.chosen k hop (pendingAtRow s.chosen tagged)) :
    PublicSourceBody mem c s' q' ups n tagged' (publicSourceWaits entries s.chosen k (.resolving hop)) refusal := by
  obtain ⟨sock, _, _, _, _, next⟩ := sends
  obtain ⟨_, _, row, view', size⟩ := udp_waiting_queue (udpRowsOkOfLawful storage.rows) (.of_chain storage.metas) next.read
    next.view run
  rw [next.waiting] at view'
  exact b.waiting inside (.of_tx row size) next.view (List.getElem?_eq_some_iff.1 next.get).1 v6 view' runs pending

/-- What `entries` are after the datagram at index `k` of row `i` left and the row was checked. -/
def publicSourceDropped (c : Cfg) (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : List PublicSourceEntry :=
  (publicSourceLeft entries i k).map (.onRow i (·.rechecked c.s4 c.s6 c.addrs))

variable {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
  {n i : Usize} {k : Nat} {u u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}
  {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
  {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
include storage

/-- One of `entries` left its row. -/
theorem PublicSourceState.entry_left (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (inside : i.val < n.val) (sends : UdpSendsAt mem u i k) (one : publicSourceAt entries i k = true)
    (left_ : ∃ sock tx, NextLeft mem u u' i sock tx) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged (publicSourceLeft entries i k) refusal :=
  st.moved (st.body.next_left storage inside sends left_ (.refl st.body.agrees st.body.queueMap i) (publicPending_entry _ one).1.symm)
    (by obtain ⟨_, _, gone⟩ := left_; rw [gone.row.fields]) (.left entries i k) (st.checks.next_left left_)

/-- Native code checked the sources of row `i` again. -/
theorem PublicSourceState.row_rechecked {rows' : Rows} {sock : Socket U P}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) (inside : i.val < n.val)
    (read : (uRowsNd mem).row u.rows i = ok (some sock)) (recheck : Rechecked mem u i rows') :
    PublicSourceState mem c₀ facts₀ n { u with rows := rows' } l h q tagged
      (entries.map (.onRow i (·.rechecked (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6
        (cfgWithLive c₀ q.live).addrs))) refusal := by
  have config := st.body.config
  obtain ⟨_, _, _, queue⟩ := (st.body.fifo i sock inside read).tx
  obtain ⟨_, _, _, w, checks, view, checked⟩ := udp_row_rechecked (.of_chain storage.metas)
    (udpRowsOkOfLawful storage.rows) config.source4 config.source6 config.addresses read queue.view recheck
  exact st.moved (st.body.row_rechecked inside w queue.view view checked) rfl (.rechecked entries i _ _ _)
    (st.checks.written w.toOneRow (checks (st.checks _ _ read).1))

/-- UDP refused one of `entries`, and checked the sources of its row again. -/
theorem PublicSourceState.entry_dropped {rows' : Rows}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal) (inside : i.val < n.val)
    (sends : UdpSendsAt mem u i k) (one : publicSourceAt entries i k = true) (refuse : Udp.refuse mem u i = ok u')
    (recheck : Rechecked mem u' i rows') :
    PublicSourceState mem c₀ facts₀ n { u' with rows := rows' } l h q tagged
      (publicSourceDropped (cfgWithLive c₀ q.live) entries i k) refusal := by
  have ⟨_, _, _, _, _, next⟩ := sends
  have left_ := udp_refuse_next (udpRowsOkOfLawful storage.rows) next.read refuse
  have ⟨_, gone⟩ := left_
  exact (st.entry_left storage inside sends one ⟨_, left_⟩).row_rechecked storage inside gone.row.written recheck

/-- The state once `pull` or `prepare` chose the row `i`, and what that row sends next. -/
theorem PublicSourceState.selected {now : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (select : UdpSelectRun mem n u now u' (some i)) :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal ∧ ∃ k, UdpSendsAt mem u' i k :=
  have st' := st.with_selection (udpRowsOkOfLawful storage.rows) select.frame select.count select.rows
  ⟨st', st'.body.sends (select.chosen i rfl)⟩

/-- The chosen row was put off. Link's and IP's answer is not part of the run. -/
theorem PublicSourceState.deferred {now : U64} {sock : Socket U P}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (read : (uRowsNd mem).row u.rows u.chosen = ok (some sock)) (run : udpDeferred mem u now = ok u') :
    u'.send_error = u.send_error ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal := by
  have rows := udpRowsOkOfLawful storage.rows
  obtain ⟨frame, _, one⟩ := udp_deferred_next rows read run
  exact ⟨by rw [frame], st.with_selection rows (by unfold UdpPullFrame; rw [frame]) (one.count.trans st.body.count)
    fun i _ => .of_row one i⟩

end Next

#print axioms PublicSourceState.entry_dropped
#print axioms PublicSourceState.deferred

end StackGlue.Poll
