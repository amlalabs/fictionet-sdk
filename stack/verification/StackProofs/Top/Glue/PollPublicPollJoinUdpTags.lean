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

/-- The state once its owed report is handed up as a record. -/
theorem PublicSourceState.recorded_report {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (owed : u.send_error = some why) :
    ∃ q', q'.live = q.live ∧ PublicSourceDraining mem c₀ facts₀ n u
      (l ++ publicSourceRecordEvents refusal why)
      (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
        PublicUdpHistoryItem.layerEvent) q' tagged entries lookups := by
  cases refusal with
  | some r =>
    obtain ⟨_, q', draining, live⟩ := st.draining.2 why owed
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
    have b := st.body.with_owed settled u.turn u.chosen u.send_error_at none (errors := [])
      (sent := q.res.udp.host.sent - 1) (Nat.zero_le _) rfl
    refine ⟨coldWildcardDelivered q, rfl, ⟨ran, publicUdpReading_append_layer
      (step := [.up (.record (.IpResult (some u.send_error_at) (.Refused why)))]) st.kept ⟨_, ran⟩ rfl rfl
      (.cons reads .nil) .nil⟩, b.with_ups fun i => ?_, st.checks⟩
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    exact handlePort_append _ _ _

/-- Native `failed_v6` for `token`. -/
theorem PublicSourceState.failed_v6 (laws : RowsOk (rowsTg mem)) {now token : U64}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6 mem u now token = ok u') :
    ∃ marked first entries' lookups' q' tagged',
      UdpEverySocket mem (markResolutionFailed token) u.rows marked ∧
      PublicSourceScan mem n { u with rows := marked } u' entries
        (fun i => (lookups i).fail token) first entries' lookups' ∧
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
      .occupied full rfl, .nothing, ?_⟩
    rw [st.body.settled_of_owed full]
    exact ⟨base.run, base.kept, body, fun no => (full no).elim, fun no => (full no).elim, checks⟩
  · obtain ⟨clear, _⟩ := st.body.free owed
    rw [clear] at body ⊢
    have same_ : ({ u with rows := marked, send_error := none } : Udp UM U P Rows Addr) =
        { u with rows := marked } := by rw [← owed]
    have draining : PublicSourceDraining mem c₀ facts₀ n { u with rows := marked }
        (l ++ [retainedFailedV6 token]) (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) entries (fun i => (lookups i).fail token) := by
      refine ⟨base, ?_, checks⟩
      change PublicSourceBody _ _ { u with rows := marked, send_error := none } _ _ _ _ _ _ _
      rw [same_]; exact body
    obtain ⟨first, entries', lookups', took⟩ := draining.scan_failed laws owed scan
    obtain ⟨q', tagged', tags, next⟩ := draining.owes owed took
    refine ⟨marked, first, entries', lookups', q', tagged', all, took, tags, ?_⟩
    simpa only [List.append_assoc, List.singleton_append] using next

/-- Native `pull` with the report `why` owed. -/
theorem PublicSourceState.pull_owed (laws : RowsOk (rowsTg mem)) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (owed : u.send_error = some why) (run : udpPull mem u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ first entries' lookups' q' tagged',
        PublicSourceScan mem n { u with send_error := none } u' entries lookups first entries' lookups' ∧
        PublicSourceTagsLeft tagged first tagged' ∧
        PublicSourceState mem c₀ facts₀ n u'
          (l ++ publicSourceRecordEvents refusal why ++ publicSourceRefillEvents first)
          (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
            PublicUdpHistoryItem.layerEvent) q' tagged' (entries'.map (·.settled)) lookups'
          (publicSourceRefusalAfter none first) := by
  obtain ⟨owner, _⟩ := st.draining.2 why owed
  obtain ⟨_, _, draining⟩ := st.recorded_report owed
  have empty := draining.slot none
  have ran := (pull_ip_refusal_effect mem u now owed).symm.trans run
  obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  obtain ⟨first, entries', lookups', took⟩ := empty.scan_failed laws rfl failed
  obtain ⟨q', tagged', tags, next⟩ := empty.owes rfl took
  exact ⟨rfl, owner, first, entries', lookups', q', tagged', took, tags, next⟩

end Native

#print axioms PublicSourceState.failed_v6
#print axioms PublicSourceState.pull_owed

end StackGlue.Poll
