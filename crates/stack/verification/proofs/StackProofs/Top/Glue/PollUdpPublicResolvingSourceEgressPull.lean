import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import UdpLayer.Top.UnsendableDropped

/-! # Native `pull` on the datagram the chosen row sends next

With no SEND error owed the datagram stays for `prepare`, or its source is looked up and found, or it can never
go: then it leaves, the sources of its row are checked again, and the answer says why. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Pull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- The datagram is one of `entries`. -/
theorem PublicSourceState.pull_entry {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u s1 u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {e : PublicSourceEntry} {now : U64} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n s1 l h q tagged entries refusal) (idle : u.send_error = none)
    (select : UdpSelectRun mem n u now s1 (some e.slot)) (queued : e ∈ entries) (sends : UdpSendsAt mem s1 e.slot e.pos)
    (run : udpPull mem u now = ok (p, u')) :
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged entries refusal) ∨
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged
      (entries.map (.onRow e.slot (·.rechecked (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6
        (cfgWithLive c₀ q.live).addrs))) refusal) ∨
    ∃ why, p = .Up (.Unsent e.slot why e.occ.remote) ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged
      (publicSourceDropped (cfgWithLive c₀ q.live) entries e.slot e.pos) refusal := by
  have ⟨_, _, _, _, _, next⟩ := sends
  have inside := (select.chosen _ rfl).1
  obtain ⟨_, _, w⟩ := st.body.front queued next.toUdpQueuedAt
  rcases udp_pull_of_next idle select next.first run with ⟨rfl, rfl⟩ | ⟨_, ran⟩
  · exact .inl ⟨rfl, st⟩
  obtain ⟨_, _, _, _, rfl, _, drop, recheck, rfl⟩ := udp_unsendable_head ((first_copy_ok mem _ _ _).mpr next.first) ran
  cases drop with
  | kept => exact .inr (.inl ⟨rfl, st.row_rechecked storage inside next.read recheck⟩)
  | dropped refuse =>
    exact .inr (.inr ⟨_, by rw [show e.occ.remote = _ from w.remoteEq.symm]; rfl, st.entry_dropped storage inside sends
      (publicSourceAt_iff.mpr ⟨e, queued, rfl, rfl⟩) refuse recheck⟩)

/-- The datagram is an ordinary one. -/
theorem PublicSourceState.pull_ordinary {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n i : Usize} {k : Nat}
    {u s1 u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {now : U64} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n s1 l h q tagged entries none) (idle : u.send_error = none)
    (select : UdpSelectRun mem n u now s1 (some i)) (sends : UdpSendsAt mem s1 i k)
    (ordinary : publicSourceAt entries i k = false) (run : udpPull mem u now = ok (p, u')) :
    (p = .Nothing ∧ PublicSourceState mem c₀ facts₀ n u' l h q tagged entries none) ∨
    ∃ earlier packet later why reason destination q',
      tagged = earlier ++ (i, packet) :: later ∧
      (pendingAtRow i earlier).length = publicOrdinaryBefore entries i k ∧
      toAddress destination = packet.request.destination ∧ p = .Up (.Unsent i reason destination) ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why])
        (h ++ (pulled p).map PublicUdpHistoryItem.layerEvent) q' (earlier ++ later)
        (publicSourceDropped (cfgWithLive c₀ q.live) entries i k) none := by
  have laws := udpRowsOkOfLawful storage.rows
  have ⟨_, _, _, _, m, next⟩ := sends
  have inside := (select.chosen _ rfl).1
  have free : s1.send_error = none := by rw [select.frame]; exact idle
  have b := st.body
  obtain ⟨_, noErrors⟩ := b.free free
  obtain ⟨earlier, packet, later, rfl, before, sent, queued⟩ := b.ordinary_front inside next.toUdpQueuedAt ordinary
  rcases udp_pull_of_next idle select next.first run with ⟨rfl, rfl⟩ | ⟨cannot, ran⟩
  · exact .inl ⟨rfl, st⟩
  obtain ⟨notLocal, why, verdict, reason, allowed⟩ :=
    sent.head_verdict laws b.config b.bootstrapMode b.boot b.count next.first next.bound cannot
  obtain ⟨rfl, mid, _, refuse, recheck, rfl⟩ := udp_unsendable_dropped verdict ran
  have left_ := udp_refuse_next laws next.read refuse
  have ⟨_, gone⟩ := left_
  obtain ⟨runs, pending⟩ := PublicSourceRunStep.left (q := q.res) (packet := packet) (later := later) ordinary before
  have body := b.next_left storage inside sends ⟨_, left_⟩ runs pending
  have held : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← b.queueMap, List.map_append, List.map_cons]
  let q' : RunWithConfig :=
    { res := { udp := { q.res.udp with sending := ((earlier ++ later).map Prod.snd).map Udp.Host.PendingSend.taken }
               pending := (earlier ++ later).map Prod.snd }
      live := q.live }
  have step : RetainedUdpEvent.step facts₀ c₀ q (coldWildcardOrdinaryRefusal c₀ q packet why) q' :=
    ⟨rfl, b.agrees, rfl, by rw [effectiveConfigFacts_sendFacts q.live sendFacts],
      earlier.map Prod.snd, packet, later.map Prod.snd, held, rfl, rfl,
      st.slotSound free noErrors packet queued, allowed, List.map_append, by simp [q']⟩
  have run' := Rfc.Runs.snoc st.run step
  let ab : Ab := .Unsent i (if notLocal then .SourceNotLocal else .DoesNotFit) m.remote
  have reading : udpPullReading.up (.record ab) (.inl (.result (.send (.refused why)))) := by
    rcases reason with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have left : PublicSourceState mem c₀ facts₀ n mid (l ++ [coldWildcardOrdinaryRefusal c₀ q packet why])
      (h ++ (pulled (.Up ab)).map PublicUdpHistoryItem.layerEvent) q' (earlier ++ later) (publicSourceLeft entries i k)
      none := by
    refine ⟨run', publicUdpReading_append_layer (step := pulled (.Up ab)) st.kept ⟨_, run'⟩ rfl rfl (.cons reading .nil)
      .nil, body.with_ups fun hd => ?_, fun _ _ x hx => st.slotSound free noErrors x ?_,
      fun _ e' he hop failed => ?_, st.checks.next_left ⟨_, left_⟩⟩
    · rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
      exact handlePort_append _ _ _
    · rw [held]
      rw [show q'.res.pending = earlier.map Prod.snd ++ later.map Prod.snd from List.map_append] at hx
      exact (List.mem_append.mp hx).elim (List.mem_append_left _)
        fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · obtain ⟨e, old, was⟩ := NoNewFailure.left entries i k e' he hop failed
      exact st.lookupSound free e old hop was
  exact .inr ⟨earlier, packet, later, why, _, _, q', rfl, before, sent.destination, rfl,
    left.row_rechecked storage inside gone.row.written recheck⟩

end Pull

#print axioms PublicSourceState.pull_entry
#print axioms PublicSourceState.pull_ordinary

end StackGlue.Poll
