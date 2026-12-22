import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupOwing
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingFailed

/-! # The notice that an IPv6 lookup failed, and the pull of an owed report

`failed_v6` marks every row that waits for the token. With no report owed the
first entry of the first row marked then leaves. A pull of an owed report hands it
up, and the same call may take one more such entry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Mark

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Frame for the native marking loop: only waits change in the table and only
resolutions in the run. -/
theorem PublicSourceBody.mark_failed {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)} {token : U64}
    {after : Rows} (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal)
    (all : UdpEverySocket mem (markResolutionFailed token) s.rows after) :
    PublicSourceBody mem c { s with rows := after }
      { q with pending := Udp.Host.recordResolutionFailure token.val q.pending } ups n
      (tagged.map (pendingAfterFailedV6 token)) entries (fun i => (lookups i).fail token) refusal := by
  have agrees : (Udp.Host.recordResolutionFailure token.val q.pending).map Udp.Host.PendingSend.taken =
      q.udp.sending := (Udp.Host.ResolutionStep.failed q.pending token.val).keeps_taken.trans b.agrees
  have queueMap : (tagged.map (pendingAfterFailedV6 token)).map Prod.snd =
      Udp.Host.recordResolutionFailure token.val q.pending := by
    rw [← b.queueMap]
    simp only [Udp.Host.recordResolutionFailure, List.map_map, Function.comp_def]
  have atRow : ∀ i, pendingAtRow i (tagged.map (pendingAfterFailedV6 token)) =
      (pendingAtRow i tagged).map fun packet =>
        { packet with resolution := packet.resolution.recordFailure token.val } := fun i =>
    pendingAtRow_map i (fun packet : Udp.Host.PendingSend =>
      { packet with resolution := packet.resolution.recordFailure token.val }) tagged
  have live : ∀ {i}, (∃ sock, (uRowsFk mem).row s.rows i = ok (some sock)) →
      ∃ sock, (uRowsFk mem).row after i = ok (some sock) := fun ⟨_, read⟩ => ⟨_, all.fwd read⟩
  have present : ∀ e ∈ tagged.map (pendingAfterFailedV6 token), e.1.val < n.val ∧
      ∃ sock, (uRowsFk mem).row after e.1 = ok (some sock) := by
    intro e member
    obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
    exact ⟨(b.tagPresent old here).1, live (b.tagPresent old here).2⟩
  have count : (uRowsFk mem).count after = ok n := all.count.trans b.count
  exact { b with
    count := count
    slots := (udpSlotCount_replace (uRowsFk mem) b.count count fun i _ =>
      ⟨fun ⟨_, read⟩ => let ⟨old, here, _⟩ := all.back read; ⟨old, here⟩, live⟩).trans b.slots
    ports := fun p => (b.ports p).trans
      ⟨fun ⟨i, sock, at_, eq⟩ => ⟨i, _, ⟨at_.lt, all.fwd at_.row, at_.bound⟩, eq⟩, fun ⟨i, sock, at_, eq⟩ => by
        obtain ⟨old, here, rfl⟩ := all.back at_.row
        exact ⟨i, old, ⟨at_.lt, here, at_.bound⟩, eq⟩⟩
    apart := fun i j si sj hi hj ri rj pi pj ne => by
      obtain ⟨oi, hereI, rfl⟩ := all.back ri
      obtain ⟨oj, hereJ, rfl⟩ := all.back rj
      exact b.apart i j oi oj hi hj hereI hereJ pi pj ne
    report := by
      have old := b.report
      cases refusal with
      | none => exact old
      | some r => obtain ⟨err, errAt, errors, lt, row⟩ := old; exact ⟨err, errAt, errors, lt, live row⟩
    perm := by
      have sorted := flatMap_filterMap_perm_map (n := n) fun e he => (present e he).1
      rw [queueMap, agrees] at sorted; exact sorted
    boot := boot_congr b.boot rfl (fun i sock _ read => ⟨_, all.fwd read, ⟨rfl, rfl, rfl, rfl⟩⟩)
      (fun i sock _ read => let ⟨old, here, eq⟩ := all.back read
        ⟨old, here, by rw [eq]; exact ⟨rfl, rfl, rfl, rfl⟩⟩)
    agrees := agrees
    queueMap := queueMap
    present := fun e he => ⟨(b.present e he).1, live (b.present e he).2⟩
    heads := fun i sock inside read nonempty => by
      obtain ⟨old, here, rfl⟩ := all.back read
      have head := b.heads i old inside here nonempty
      split at head
      · rename_i top
        rw [ite_eq_left top]
        simp only [markResolutionFailed, head]
        cases lookups i with
        | none | failed _ => rfl
        | resolving hop =>
          by_cases eq : hop = token <;> simp [ColdWildcardLookup.fail, ColdWildcardLookup.native, eq]
      · rename_i top
        rw [ite_eq_right top, atRow, List.head?_map]
        obtain ⟨packet, first, status⟩ := head
        exact ⟨_, by rw [first]; rfl, status.record_failure token⟩
    emptyRow := fun i inside read => by
      have old := b.emptyRow i inside (all.none_back read)
      exact ⟨by rw [atRow, old.1]; rfl, old.2⟩
    fifo := fun i sock inside read => by
      obtain ⟨old, here, rfl⟩ := all.back read
      obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i old inside here
      refine ⟨handle, RxQueue.socket rx rfl rfl rfl rfl, es, met, pay, tx.view, tx.cap, tx.tracked, ?_, tx.plain⟩
      rw [atRow, List.forall₂_map_right_iff]
      exact tx.ordinary.imp fun _ _ sent => sent.with_resolution _
    tailsReady := fun i packet member => by
      rw [atRow, ← List.map_drop, List.mem_map] at member
      obtain ⟨old, here, rfl⟩ := member
      simp only [b.tailsReady i old here, Udp.Host.SendResolution.recordFailure]
    tagPresent := present
    emptyReady := fun i sock inside read empty => by
      obtain ⟨old, here, rfl⟩ := all.back read
      simp only [markResolutionFailed, b.emptyReady i old inside here empty]
    lookupHead := fun i some_ => b.lookupHead i (ColdWildcardLookup.fail_ne_none.mp some_) }

end Mark

theorem publicSourceLookupFailures_model (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (token : U64) : (publicSourceLookupFailures entries lookups token).model = [] := by
  unfold publicSourceLookupFailures
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i event eq
      split at eq
      · split at eq
        · split at eq
          · obtain rfl := Option.some.inj eq; exact ih
          · cases eq
        · cases eq
      · cases eq

theorem publicSourceLeftLogs_model (first : List PublicSourceDrop) :
    PublicUdpLog.model (first.flatMap (·.leftLog)) = [] := by
  induction first with
  | nil => rfl
  | cons d rest ih => rw [List.flatMap_cons, PublicUdpLog.model_append, d.leftLog_model, ih]; rfl

/-- A lookup left has the first entry it had. -/
theorem PublicSourceLookupsLogged.drops {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    (gone : Usize → Nat) : PublicSourceLookupsLogged (publicSourceAfterDrops gone entries) (lookups.left gone) log :=
  old.kept fun i hop some_ => by
    have none_ : gone i = 0 := by
      by_contra no
      rw [show lookups.left gone i = .none from ite_eq_right no] at some_; cases some_
    rw [show lookups.left gone i = lookups i from ite_eq_left none_] at some_
    refine ⟨some_, fun e he slot pos => ⟨e, mem_publicSourceAfterDrops.mpr ?_, rfl, pos⟩⟩
    rw [slot, none_, Nat.add_zero, e.at_self]; exact he

section Calls

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `history` with more of the run and the log, from its two parts. -/
theorem PublicSourceHistory.recorded_at {history : PublicSourceHistory} {set' : Sockets}
    {ordinary : List RetainedUdpEvent} {log : PublicUdpLog} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {lookups : ColdWildcardLookups} (logged : PublicSourceLookupsLogged entries lookups history.log.lookups)
    (st : PublicSourceState (udpMemOf udp) c₀ facts₀ n set'.udp.udp (history.ordinary ++ ordinary)
      (history.log.model ++ log.model) q tagged entries lookups refusal) :
    (history.next ordinary log entries refusal lookups).OnRows udp c₀ facts₀ n set' := by
  refine ⟨?_, q, tagged, ?_⟩
  · change PublicSourceLookupsLogged entries lookups (PublicUdpLog.lookups (history.log ++ log))
    rw [PublicUdpLog.lookups_append]; exact logged.more _
  · change PublicSourceState _ c₀ facts₀ n _ (history.ordinary ++ ordinary)
      (PublicUdpLog.model (history.log ++ log)) q tagged entries lookups refusal
    rw [PublicUdpLog.model_append]; exact st

/-- The notice that the lookup `token` failed. -/
theorem publicSource_failed_v6_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {now token : U64}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 (udpMemOf udp)
      set.udp.udp now token = ok u') :
    ∃ marked first entries' lookups',
      PublicSourceFailed udp c₀ facts₀ n history set u' token marked first entries' lookups' := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨marked, all, scan⟩ := udp_failed_v6_marks (now := now) laws st.body.count run
  let lost : ColdWildcardLookups := fun i => (history.lookups i).fail token
  have loggedLost : PublicSourceLookupsLogged history.entries lost history.log.lookups := fun i hop some_ =>
    logged i hop (by rw [← ColdWildcardLookup.fail_hop token]; exact some_)
  have base := PublicSourceRunKept.lookupFailed ⟨st.run, st.kept⟩ st.body.agrees token
  have body := (st.body.mark_failed all).with_ups
    (handlePort_layer_quiet history.log.model (step := [.failed token.val]) rfl)
  have checks : UdpTableChecksTrue (udpMemOf udp) (cfgWithLive c₀ q.live) { set.udp.udp with rows := marked } :=
    fun i sock read => by
      obtain ⟨old, here, rfl⟩ := all.back read
      exact st.checks i old here
  have model : ∀ first : List PublicSourceDrop, PublicUdpLog.model (publicLayerLog [.failed token.val] ++
      publicSourceLookupFailures history.entries history.lookups token ++ first.flatMap (·.leftLog)) =
        [PublicUdpHistoryItem.layerEvent (.failed token.val)] := fun first => by
    rw [PublicUdpLog.model_append, PublicUdpLog.model_append, publicSourceLookupFailures_model,
      publicSourceLeftLogs_model, List.append_nil, List.append_nil]; rfl
  cases owed : set.udp.udp.send_error with
  | some why =>
    have stays : Udp.queue_failed_v6 (udpMemOf udp) { set.udp.udp with rows := marked } =
        ok { set.udp.udp with rows := marked } := by
      simp [Udp.queue_failed_v6, owed, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    have full : set.udp.udp.send_error ≠ none := by rw [owed]; simp
    have next : PublicSourceState (udpMemOf udp) c₀ facts₀ n { set.udp.udp with rows := marked }
        (history.ordinary ++ [retainedFailedV6 token])
        (history.log.model ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) history.entries lost history.refusal :=
      ⟨base.run, base.kept, st.notUnfit, body, fun no => (full no).elim, fun no => (full no).elim, checks⟩
    rw [← st.body.settled_of_owed full] at next
    exact ⟨marked, [], _, _, all, .occupied full rfl, PublicSourceHistory.recorded_at loggedLost.settled
      (by rw [model]; exact next)⟩
  | none =>
    obtain ⟨clear, _⟩ := st.body.free owed
    rw [clear] at body
    have same_ : ({ set.udp.udp with rows := marked, send_error := none } : UdpState) =
        { set.udp.udp with rows := marked } := by rw [← owed]
    have draining : PublicSourceDraining (udpMemOf udp) c₀ (cfgWithLive c₀ q.live) facts₀ n set.udp.udp.source4 set.udp.udp.source6
        set.udp.udp.addresses { set.udp.udp with rows := marked } (history.ordinary ++ [retainedFailedV6 token])
        (history.log.model ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) history.entries lost := by
      refine ⟨base, .refl _, ?_, checks⟩
      change PublicSourceBody _ _ { set.udp.udp with rows := marked, send_error := none } _ _ _ _ _ _ _
      rw [same_]; exact body
    obtain ⟨first, entries', lookups', took, causes⟩ := draining.scan_failed laws (sized := False) owed
      (fun no => no.elim) scan fun _ => 0
    obtain ⟨q', tagged', next⟩ := PublicSourceDraining.owes (c₀ := c₀)
      (q := { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } })
      (u := { set.udp.udp with rows := marked }) draining
      owed took causes
    refine ⟨marked, first, entries', lookups', all, took,
      PublicSourceHistory.recorded_at (q := q') (tagged := tagged') ?_ ?_⟩
    · rw [took.left.1, took.left.2]; exact (loggedLost.drops _).settled
    · rw [model, clear]
      simpa only [List.append_assoc, List.singleton_append] using next

/-- One pull while a report is owed. -/
theorem publicSource_pull_owed_on_rows (storage : UdpStorageLaws (udpMemOf udp))
    {history : PublicSourceHistory} {set : Sockets} {u' : UdpState} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled Ab}
    (initial : history.OnRows udp c₀ facts₀ n set) (owed : set.udp.udp.send_error = some why)
    (run : udpPull (udpMemOf udp) set.udp.udp now = ok (p, u')) :
    ∃ first entries' lookups',
      PublicSourceOwedPulled udp c₀ facts₀ n history set u' why p first entries' lookups' := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨logged, q, tagged, st⟩ := initial
  obtain ⟨row, owner, q₁, draining, live₁⟩ := st.draining.2 why owed
  rw [← live₁] at draining
  have empty := draining.slot none
  have ran := (pull_ip_refusal_effect (udpMemOf udp) set.udp.udp now owed row).symm.trans run
  obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨first, entries', lookups', took, causes⟩ := empty.scan_failed laws (sized := False) rfl
    (fun no => no.elim) failed fun _ => 0
  obtain ⟨q', tagged', next⟩ := PublicSourceDraining.owes (c₀ := c₀) (q := q₁) (u := { set.udp.udp with send_error := none }) empty rfl
    took causes
  -- Nothing here had a chosen source: a report was owed.
  have settled : entries'.map (·.settled) = entries' := by
    have old := st.body.settled_of_owed (by rw [owed]; simp)
    rw [took.left.1]
    unfold publicSourceAfterDrops
    rw [List.map_filterMap]
    refine List.filterMap_congr fun e he => ?_
    have same_ : e.settled = e := by
      rw [← old] at he
      obtain ⟨o, _, rfl⟩ := List.mem_map.mp he
      exact o.settled_settled
    split
    · rfl
    · refine congrArg some ?_
      cases e with
      | named _ | bootstrap _ | late _ _ => rfl
      | wildcard t =>
        obtain ⟨occ, pos, kind⟩ := t
        cases kind with
        | prepared _ => cases same_
        | _ => rfl
  rw [settled] at next
  refine ⟨first, entries', lookups', rfl, owner, took,
    PublicSourceHistory.recorded_at (q := q') (tagged := tagged') ?_ ?_⟩
  · rw [took.left.1, took.left.2]; exact logged.drops _
  · rw [PublicUdpLog.model_append, publicSourceLeftLogs_model, List.append_nil, ← List.append_assoc]
    exact next

end Calls

#print axioms publicSource_failed_v6_on_rows
#print axioms publicSource_pull_owed_on_rows

end StackGlue.Poll
