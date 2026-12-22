import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed

/-! # The failed lookup and the owed pull, with what left the ordinary queue

`publicSource_failed_v6_on_rows` and `publicSource_pull_owed_on_rows` say only that some
ordinary queue matches the state after. An accepted ordinary datagram keeps its number,
so here the queue after is the one before without the packet that left. The pull hands
its report up as a record, which is how the composition of the layers reads it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The ordinary queue after a scan took `first`. -/
inductive PublicSourceTagsLeft (tagged : List (Usize × Udp.Host.PendingSend)) :
    List PublicSourceDrop → List (Usize × Udp.Host.PendingSend) → Prop
  | nothing : PublicSourceTagsLeft tagged [] tagged
  | entry {d : PublicSourceDrop} {occ : PublicSourceOccurrence} (named : d.occ = some occ) :
      PublicSourceTagsLeft tagged [d] tagged
  | packet {d : PublicSourceDrop} {earlier later : List (Usize × Udp.Host.PendingSend)}
      {packet : Udp.Host.PendingSend} (plain : d.occ = none)
      (split : tagged = earlier ++ (d.slot, packet) :: later) (first : pendingAtRow d.slot earlier = []) :
      PublicSourceTagsLeft tagged [d] (earlier ++ later)

/-- The run's event when a pull hands up the ordinary refusal `why` as a record. -/
def publicSourceRecordEvents
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  if refusal.isNone then [coldWildcardDeliverEvent (ipSendRefusalOf why)] else []

/-- What the model's history gains by it. -/
def publicSourceRecordItems
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) (report : Ab) :
    List UdpPullHistoryItem :=
  if refusal.isNone then [.up (.record report)] else []

section Native

variable {UM U P Rows Addr : Type}
private abbrev rowsTg (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
  {u u' : Udp UM U P Rows Addr}
  {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
  {tagged : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
  {lookups lookups' : ColdWildcardLookups}
  {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

/-- `PublicSourceDraining.owes` with the ordinary queue named. -/
theorem PublicSourceDraining.owes_tags {gone : Usize → Nat} {sized : Prop} {first : List PublicSourceDrop}
    (st : PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u l h q tagged entries lookups)
    (free : u.send_error = none)
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups')
    (causes : ∀ d ∈ first, ∃ token, d.cause = .lookup token) :
    ∃ q' tagged', PublicSourceTagsLeft tagged first tagged' ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ publicSourceRefillEvents first) h q' tagged'
        (entries'.map (·.settled)) lookups' (publicSourceRefusalAfter none first) := by
  have same_ : ({ u with send_error := none } : Udp UM U P Rows Addr) = u := by rw [← free]
  have b : PublicSourceBody mem (cfgWithLive c₀ q.live) u q.res (publicUdpPortHistory h) n tagged entries lookups
      none := by
    have b := st.body
    change PublicSourceBody mem _ { u with send_error := none } _ _ _ _ _ _ _ at b
    rwa [same_] at b
  cases scan with
  | occupied owed _ => exact (owed free).elim
  | nothing _ clean _ eq =>
    subst eq
    obtain ⟨slot, looks⟩ := st.sound clean
    refine ⟨q, tagged, .nothing, ?_⟩
    rw [show publicSourceRefillEvents [] = [] from rfl, List.append_nil]
    exact ⟨st.base.run, st.base.kept, .inl free, b.settled, fun _ => slot, fun _ => looks, st.checks⟩
  | took d _ drop _ frame =>
    obtain ⟨token, cause⟩ := causes d List.mem_cons_self
    obtain ⟨sock, tx', es, met, pay, read, after, view, view', holds, _⟩ := drop.head
    rw [cause] at holds
    have w : UdpSendRowWritten mem u { u with rows := u'.rows } d.slot sock
        { sock with tx := tx', wait_v6 := .None } :=
      ⟨rfl, drop.count, read, after, drop.other, rfl, rfl, rfl, rfl, rfl⟩
    have checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u' :=
      UdpTableChecksTrue.written (u := u) (u' := { u with rows := u'.rows }) st.checks w
        (show UdpRowChecksTrue _ sock from st.checks _ _ read)
    have why : d.why = .AddressUnreachable6 := by unfold PublicSourceDrop.why; rw [cause]
    have at_ : d.owedAt = d.slot := by unfold PublicSourceDrop.owedAt; rw [cause]
    rw [why, at_] at frame
    have owed : u'.send_error ≠ none := by rw [frame]; simp
    have row : u'.send_error_at ≠ UNFIT := by rw [frame]; exact drop.slot_ne
    cases front : publicSourceAt entries d.slot 0 with
    | true =>
      obtain ⟨occ, named⟩ := Option.isSome_iff_exists.mp ((publicSourceOccAt_isSome ..).trans front)
      obtain ⟨e, _, slot, _, eqOcc⟩ := publicSourceOccAt_some named
      have slot : occ.slot = d.slot := by rw [← eqOcc]; exact slot
      have left := (b.entry_left drop.inside front w rfl view view').settled
      have owing := left.owes (occ := occ) free (publicSource_settled_twice _) (by rw [slot]; exact drop.inside)
        ⟨_, by rw [slot]; exact after⟩ u.turn u.chosen .AddressUnreachable6
      rw [slot] at owing
      refine ⟨q, tagged, .entry (drop.occ.trans named), ?_⟩
      rw [show publicSourceRefillEvents [d] = [] by
          unfold publicSourceRefillEvents; simp [drop.occ, named], List.append_nil,
        show publicSourceRefusalAfter none [d] = some (occ, .AddressUnreachable6) by
          change d.occ.map _ = _; rw [drop.occ, named, why]; rfl]
      refine ⟨st.base.run, st.base.kept, .inr row, ?_, fun no => (owed no).elim, fun no => (owed no).elim, checks⟩
      rw [frame]; exact owing
    | false =>
      have none_ : publicSourceOccAt entries d.slot 0 = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [publicSourceOccAt_isSome, front]; simp)
      obtain ⟨earlier, packet, later, split, head, status, _, _⟩ :=
        b.ordinary_front drop.inside front read view
      rw [holds.1] at status
      obtain ⟨_, debt⟩ := status.failed_token
      have whole := b
      rw [split] at whole
      have left := (whole.ordinary_left drop.inside front head w rfl view view').settled
      have owing := left.with_owed (publicSource_settled_twice _) u.turn u.chosen d.slot
        (some .AddressUnreachable6) (.inr drop.slot_ne) (errors := [.addressUnreachable6])
        (sent := q.res.udp.host.sent + 1) (Nat.succ_le_succ (Nat.zero_le _)) rfl
      have ran := st.base.refill b.agrees (by rw [← b.queueMap, split]) debt (b.free free).2
      refine ⟨coldWildcardLookupRefused q (earlier ++ later), earlier ++ later,
        .packet (drop.occ.trans none_) split head, ?_⟩
      rw [show publicSourceRefillEvents [d] = [coldWildcardRefillEvent] by
          unfold publicSourceRefillEvents; simp [drop.occ, none_],
        show publicSourceRefusalAfter none [d] = none by
          change d.occ.map _ = _; rw [drop.occ, none_]; rfl,
        ColdWildcardLookups.set_idle (b.ordinary_idle front)]
      refine ⟨ran.run, ran.kept, .inr row, ?_, fun no => (owed no).elim, fun no => (owed no).elim, checks⟩
      rw [frame]; exact owing

/-- The state once its owed report is handed up as a record. -/
theorem PublicSourceState.recorded_report {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (owed : u.send_error = some why) :
    ∃ q', q'.live = q.live ∧ PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u
      (l ++ publicSourceRecordEvents refusal why)
      (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
        PublicUdpHistoryItem.layerEvent) q' tagged entries lookups := by
  cases refusal with
  | some r =>
    obtain ⟨_, _, q', draining, live⟩ := st.draining.2 why owed
    obtain ⟨occ, reason⟩ := r
    have quiet : (publicSourceHandedLog ((some (occ, reason)).map Prod.fst) why
        (.IpResult (some u.send_error_at) (.Refused why))).model = [] := by cases occ <;> rfl
    rw [quiet] at draining
    exact ⟨q', live, draining⟩
  | none =>
    have settled := st.body.settled_of_owed (by rw [owed]; simp)
    have report := st.body.report
    have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
      unfold PublicSourceReport at report; rw [owed] at report; exact report
    have sent : 0 < q.res.udp.host.sent := by
      have := st.body.sentBound; rw [errors, List.length_singleton] at this; omega
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp (.deliverError (ipSendRefusalOf why))
        (coldWildcardDelivered q).res.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], errors, rfl⟩, step := ⟨sent, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl }
    have ran := Rfc.Runs.snoc st.run
      (show RetainedUdpEvent.step facts₀ c₀ q (coldWildcardDeliverEvent (ipSendRefusalOf why))
        (coldWildcardDelivered q) from ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩)
    have reads : udpPullReading.up (.record (.IpResult (some u.send_error_at) (.Refused why)))
        (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
    have b := st.body.with_owed settled u.turn u.chosen u.send_error_at none (.inl rfl) (errors := [])
      (sent := q.res.udp.host.sent - 1) (Nat.zero_le _) rfl
    refine ⟨coldWildcardDelivered q, rfl, ⟨ran, publicUdpReading_append_layer
      (step := [.up (.record (.IpResult (some u.send_error_at) (.Refused why)))]) st.kept ⟨_, ran⟩ rfl rfl
      (.cons reads .nil) .nil⟩, .refl _, b.with_ups fun i => ?_, st.checks⟩
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    exact handlePort_append _ _ _

/-- Native `failed_v6` for `token`. -/
theorem PublicSourceState.failed_v6 (laws : RowsOk (rowsTg mem)) {now token : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now token = ok u') :
    ∃ marked first entries' lookups' q' tagged',
      UdpEverySocket mem (markResolutionFailed token) u.rows marked ∧
      PublicSourceScan mem n False { u with rows := marked } u' (fun _ => 0) entries
        (fun i => (lookups i).fail token) first entries' lookups' ∧
      (∀ d ∈ first, ∃ token, d.cause = .lookup token) ∧
      PublicSourceTagsLeft (tagged.map (pendingAfterFailedV6 token)) first tagged' ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ retainedFailedV6 token :: publicSourceRefillEvents first)
        (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)]) q' tagged' (entries'.map (·.settled)) lookups'
        (publicSourceRefusalAfter refusal first) := by
  obtain ⟨marked, all, scan⟩ := udp_failed_v6_marks (now := now) laws st.body.count run
  have base := PublicSourceRunKept.lookupFailed ⟨st.run, st.kept⟩ st.body.agrees token
  have body := (st.body.mark_failed all).with_ups
    (handlePort_layer_quiet h (step := [.failed token.val]) rfl)
  have checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) { u with rows := marked } := fun i sock read => by
    obtain ⟨old, here, rfl⟩ := all.back read
    exact st.checks i old here
  rcases Option.eq_none_or_eq_some u.send_error with owed | ⟨why, owed⟩
  rotate_left
  · have stays : Udp.queue_failed_v6 mem { u with rows := marked } = ok { u with rows := marked } := by
      simp [Udp.queue_failed_v6, owed, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    have full : u.send_error ≠ none := by rw [owed]; simp
    refine ⟨marked, [], entries, _,
      { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }, _, all,
      .occupied full rfl, (fun _ no => nomatch no), .nothing, ?_⟩
    rw [st.body.settled_of_owed full]
    exact ⟨base.run, base.kept, st.notUnfit, body, fun no => (full no).elim, fun no => (full no).elim, checks⟩
  · obtain ⟨clear, _⟩ := st.body.free owed
    rw [clear] at body ⊢
    have same_ : ({ u with rows := marked, send_error := none } : Udp UM U P Rows Addr) =
        { u with rows := marked } := by rw [← owed]
    have draining : PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses { u with rows := marked }
        (l ++ [retainedFailedV6 token]) (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) entries (fun i => (lookups i).fail token) := by
      refine ⟨base, .refl _, ?_, checks⟩
      change PublicSourceBody _ _ { u with rows := marked, send_error := none } _ _ _ _ _ _ _
      rw [same_]; exact body
    obtain ⟨first, entries', lookups', took, causes⟩ := draining.scan_failed laws (sized := False) owed
      (fun no => no.elim) scan fun _ => 0
    obtain ⟨q', tagged', tags, next⟩ := PublicSourceDraining.owes_tags (c₀ := c₀)
      (q := { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } })
      (u := { u with rows := marked }) draining
      owed took causes
    refine ⟨marked, first, entries', lookups', q', tagged', all, took, causes, tags, ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using next

/-- Native `pull` with the report `why` owed. -/
theorem PublicSourceState.pull_owed (laws : RowsOk (rowsTg mem)) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (owed : u.send_error = some why) (run : udpPull mem u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ first entries' lookups' q' tagged',
        PublicSourceScan mem n False { u with send_error := none } u' (fun _ => 0) entries lookups first entries'
          lookups' ∧
        (∀ d ∈ first, ∃ token, d.cause = .lookup token) ∧ PublicSourceTagsLeft tagged first tagged' ∧
        PublicSourceState mem c₀ facts₀ n u'
          (l ++ publicSourceRecordEvents refusal why ++ publicSourceRefillEvents first)
          (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
            PublicUdpHistoryItem.layerEvent) q' tagged' (entries'.map (·.settled)) lookups'
          (publicSourceRefusalAfter none first) := by
  obtain ⟨row, owner, _⟩ := st.draining.2 why owed
  obtain ⟨q₁, live₁, draining⟩ := st.recorded_report owed
  rw [← live₁] at draining
  have empty := draining.slot none
  have ran := (pull_ip_refusal_effect mem u now owed row).symm.trans run
  obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨first, entries', lookups', took, causes⟩ := empty.scan_failed laws (sized := False) rfl
    (fun no => no.elim) failed fun _ => 0
  obtain ⟨q', tagged', tags, next⟩ := PublicSourceDraining.owes_tags (c₀ := c₀) (q := q₁) (u := { u with send_error := none }) empty rfl
    took causes
  exact ⟨rfl, owner, first, entries', lookups', q', tagged', took, causes, tags, next⟩

end Native

#print axioms PublicSourceState.failed_v6
#print axioms PublicSourceState.pull_owed

end StackGlue.Poll
