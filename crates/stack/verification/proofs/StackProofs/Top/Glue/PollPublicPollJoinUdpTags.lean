import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupLog
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupLost
import UdpLayer.Top.RowsOk

/-! # The failed lookup and the owed pull, with what left the ordinary queue

An accepted ordinary datagram keeps its number, so the queue after is the one before
without the packet that left. The pull hands its report up as a record, which is how the
composition of the layers reads it. -/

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
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
  {u u' : Udp UM U P Rows Addr}
  {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
  {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
  {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

/-- The state once its owed report is handed up as a record. -/
theorem PublicSourceState.recorded_report {why : fictionet_interface_datagrams.SendRefusal}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (owed : u.send_error = some why) :
    ∃ q', PublicSourceDraining mem c₀ facts₀ n u
      (l ++ publicSourceRecordEvents refusal why)
      (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
        PublicUdpHistoryItem.layerEvent) q' tagged entries := by
  have report := st.body.report
  cases refusal with
  | some r =>
    obtain ⟨_, _, noErrors, _⟩ := report
    have b := st.body.with_owed u.turn u.chosen u.send_error_at none (errors := []) (sent := q.res.udp.host.sent)
      (Nat.zero_le _) rfl
    rw [← noErrors] at b
    refine ⟨q, show PublicSourceDraining mem c₀ facts₀ n u (l ++ []) (h ++ []) q tagged entries from ?_⟩
    rw [List.append_nil, List.append_nil]
    exact ⟨⟨st.run, st.kept⟩, b, st.checks⟩
  | none =>
    have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
      unfold PublicSourceReport at report; rw [owed] at report; exact report
    have sent : 0 < q.res.udp.host.sent := by
      have := st.body.sentBound; rw [errors, List.length_singleton] at this; omega
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp (.deliverError (ipSendRefusalOf why))
        (coldWildcardDelivered q).res.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], errors, rfl⟩, step := ⟨sent, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl, sockets := rfl }
    have ran := Rfc.Runs.snoc st.run
      (show RetainedUdpEvent.step facts₀ c₀ q (coldWildcardDeliverEvent (ipSendRefusalOf why))
        (coldWildcardDelivered q) from ⟨rfl, st.body.agrees, st.body.agrees, trivial, delivered, rfl⟩)
    have reads : udpPullReading.up (.record (.IpResult (some u.send_error_at) (.Refused why)))
        (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
    have b := st.body.with_owed u.turn u.chosen u.send_error_at none (errors := [])
      (sent := q.res.udp.host.sent - 1) (Nat.zero_le _) rfl
    refine ⟨coldWildcardDelivered q, ⟨ran, publicUdpReading_append_layer
      (step := [.up (.record (.IpResult (some u.send_error_at) (.Refused why)))]) st.kept ⟨_, ran⟩ rfl rfl
      (.cons reads .nil) .nil⟩, b.with_ups fun i => ?_, st.checks⟩
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]
    exact handlePort_append _ _ _

/-- Native `failed_v6` for `token`: every datagram that waited for it is marked, and one may leave. -/
theorem PublicSourceState.failed_v6 (storage : UdpStorageLaws mem) {now : U64} {token : U128}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem u now token = ok u') :
    ∃ marked lost q' tagged',
      PublicSourceScan { u with rows := marked } u' (entries.map (·.failLookup token))
        (tagged.map (pendingAfterFailedV6 token)) lost tagged' ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ retainedFailedV6 token :: lost.events)
        (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)]) q' tagged'
        (lost.entries (entries.map (·.failLookup token))) (lost.refusal refusal) := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨marked, ran, all⟩ :=
    UdpLayerSim.failed_v6_marks mem (.of_chain storage.metas) laws st.body.count st.body.reads.views now token
  have scan := ran.symm.trans run
  have base := PublicSourceRunKept.lookupFailed ⟨st.run, st.kept⟩ st.body.agrees token
  have body := (st.body.mark_failed storage all).with_ups
    (handlePort_layer_quiet h (step := [.failed token.val]) rfl)
  have checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) { u with rows := marked } := fun i sock read => by
    obtain ⟨old, here, failed⟩ := all.back (laws.inside (all.count.trans st.body.count) read) read
    rw [failed.others]
    exact st.checks i old here
  rcases Option.eq_none_or_eq_some u.send_error with free | ⟨why, owed⟩
  · obtain ⟨rfl, _⟩ := st.body.free free
    have draining : PublicSourceDraining mem c₀ facts₀ n { u with rows := marked }
        (l ++ [retainedFailedV6 token]) (h ++ [PublicUdpHistoryItem.layerEvent (.failed token.val)])
        { q with res := { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
        (tagged.map (pendingAfterFailedV6 token)) (entries.map (·.failLookup token)) := by
      refine ⟨base, ?_, checks⟩
      change PublicSourceBody _ _ { u with rows := marked, send_error := none } _ _ _ _ _ _
      rw [← free]; exact body
    obtain ⟨lost, q', tagged', took, next⟩ := draining.queue_failed storage free scan
    exact ⟨marked, lost, q', tagged', took, by
      simpa only [List.append_assoc, List.singleton_append] using next⟩
  · have stays : Udp.queue_failed_v6 mem { u with rows := marked } = ok { u with rows := marked } := by
      simp [Udp.queue_failed_v6, owed, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    have full : u.send_error ≠ none := by rw [owed]; simp
    exact ⟨marked, .nothing, _, _, .nothing rfl, base.run, base.kept, body, fun no => (full no).elim,
      fun no => (full no).elim, checks⟩

/-- Native `pull` with the report `why` owed. -/
theorem PublicSourceState.pull_owed (storage : UdpStorageLaws mem) {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled Ab}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries refusal)
    (owed : u.send_error = some why) (run : udpPull mem u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ lost q' tagged', PublicSourceScan { u with send_error := none } u' entries tagged lost tagged' ∧
        PublicSourceState mem c₀ facts₀ n u' (l ++ publicSourceRecordEvents refusal why ++ lost.events)
          (h ++ (publicSourceRecordItems refusal (.IpResult (some u.send_error_at) (.Refused why))).map
            PublicUdpHistoryItem.layerEvent) q' tagged' (lost.entries entries) (lost.refusal none) := by
  obtain ⟨_, draining⟩ := st.recorded_report owed
  have ran := (pull_ip_refusal_effect mem u now owed).symm.trans run
  obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  refine ⟨rfl, ?_, (draining.slot none).queue_failed storage rfl failed⟩
  rintro ⟨occ, reason⟩ rfl
  obtain ⟨same_, row, _⟩ := st.body.report
  exact ⟨Option.some.inj (same_.symm.trans owed), row⟩

end Native

#print axioms PublicSourceState.failed_v6
#print axioms PublicSourceState.pull_owed

end StackGlue.Poll
