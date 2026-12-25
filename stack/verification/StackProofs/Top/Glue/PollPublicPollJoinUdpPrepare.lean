import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollPublicPollJoinUdpEmit
import StackProofs.Top.Glue.PollPublicPollJoinUdpUnsent
import StackProofs.Top.Glue.PollPublicPollJoinUdpDeferred
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressQuiet

/-! # UDP's `prepare` law for any reached table

`publicUdp_prepare` is the `prepare` clause of `Lawful` for `PublicUdpOn`, with
`emit`, `unsent` and `deferred` after it. `publicUdp_waiting` is the clause of
`PublicUdpLawfulSince` for `waiting_for_v6` and `deferred`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open private prepare_of_owed prepare_chose_none from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

section Step

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {next : PublicSourceHistory} {accepted : List PublicUdpOrdinalEntry} {ended : List (Nat × UdpOutcome)}
variable {owing : Option Nat}

/-- `prepare` returns. It leaves every queue, number, lookup and owed report. If it
answers a SEND, the state is one `emit`, `unsent` and `deferred` start from. -/
theorem UdpCarried.prepare {u : UdpState} (storage : UdpStorageLaws mem)
    (carried : UdpCarried mem c₀ facts₀ n u next accepted ended owing) (now : U64) :
    ∃ o u', udpPrepare mem u now = ok (o, u') ∧
      UdpCarried mem c₀ facts₀ n u' (next.next [] [] (next.entries.map (·.settled)) next.refusal next.lookups)
        (accepted.map (PublicUdpOrdinalEntry.mapSource PublicSourceEntry.settled)) ended owing ∧
      ∀ unit, o = some unit → RetainedReady mem u' n unit := by
  have laws := udpRowsOkOfLawful storage.rows
  obtain ⟨q, tagged, st, aligned⟩ := carried.state
  obtain ⟨o, u', run⟩ := st.body.prepare_returns laws now
  have both : UdpPullFrame u u' ∧ (∀ unit, o = some unit → RetainedReady mem u' n unit) ∧
      PublicSourceState mem c₀ facts₀ n u' next.ordinary next.log.model q tagged (next.entries.map (·.settled))
        next.lookups next.refusal := by
    cases o with
    | some unit =>
      obtain ⟨clear, ⟨s1, prepared⟩, _, _, _, _, state⟩ := st.prepare_front laws run
      refine ⟨?_, fun _ same_ => Option.some.inj same_ ▸ prepared.ready, by rw [clear]; exact state⟩
      have old := prepared.select.frame
      unfold UdpPullFrame at old ⊢
      rw [prepared.state, old]
    | none =>
      refine ⟨?_, (fun _ no => nomatch no), st.prepare_none storage run⟩
      by_cases free : u.send_error = none
      · obtain ⟨s1, r, select⟩ := udp_select_run laws st.body.count now
        obtain rfl := prepare_chose_none free select run
        have frame := select.frame
        unfold UdpPullFrame at frame ⊢
        conv_lhs => rw [frame]
      · obtain ⟨_, rfl⟩ := prepare_of_owed free run
        unfold UdpPullFrame; rfl
  obtain ⟨frame, ready, state⟩ := both
  let after := next.next [] [] (next.entries.map (·.settled)) next.refusal next.lookups
  have ⟨aligned', _, _, get⟩ := aligned.source_frame (after := after) PublicSourceEntry.settled
    (fun item => ⟨item.settled_occ, item.settled_pos⟩) rfl rfl (by simp [after, PublicSourceHistory.next])
  refine ⟨o, u', run, ⟨carried.ledger.settled, ⟨?_, fun id some_ => ?_⟩, ?_, q, tagged, ?_,
    aligned'⟩, ready⟩
  · rw [frame]; exact carried.owes.slot
  · obtain ⟨entry, read, row⟩ := carried.owes.row id some_
    exact ⟨_, by rw [get, read, Option.map_some], by rw [frame]; exact row⟩
  · change PublicSourceLookupsLogged _ _ (PublicUdpLog.lookups (next.log ++ []))
    rw [List.append_nil]; exact carried.logged.settled
  · change PublicSourceState _ c₀ facts₀ n u' (next.ordinary ++ []) (PublicUdpLog.model (next.log ++ [])) _ _ _ _ _
    rw [List.append_nil, List.append_nil]; exact state

end Step

variable {p : PublicProfile} {m : PublicModel p}

/-- The state `prepare` left, with the SEND it answered. -/
private theorem since_prepared {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    (since : PublicUdpOn m u h) (now : U64) :
    ∃ o u', udpPrepare p.udp.fictionet_layer_udpmemoryMemoryInst u now = ok (o, u') ∧ PublicUdpOn m u' h ∧
      ∀ unit, o = some unit → RetainedReady p.udp.fictionet_layer_udpmemoryMemoryInst u' m.base.udpRows unit := by
  obtain ⟨next, log, accepted, ends, owing, ⟨ordinary, run⟩, logged, crossing, written, bootstraps, noUdpCall,
    carried⟩ := since.carried
  obtain ⟨o, u', ran, after, ready⟩ := carried.prepare p.storage.udpLayer now
  obtain ⟨old, sends, reads⟩ := written
  refine ⟨o, u', ran, after.on ⟨ordinary, ?_⟩ ⟨?_, logged.2⟩ crossing ⟨old, sends.trans ?_, reads⟩
    (bootstraps.trans (.mapSource accepted .settled)) noUdpCall, ready⟩
  · change next.ordinary ++ [] = _; rw [List.append_nil]; exact run
  · change next.log ++ [] = _; rw [List.append_nil]; exact logged.1
  · change _ = PublicUdpLog.sends (next.log ++ []); rw [List.append_nil]

/-- `Lawful.prepare` of UDP, for any reached table. -/
theorem publicUdp_prepare {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64)
    (since : PublicUdpOn m u h) : ∃ o u' h',
      (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare u now = ok (o, u') ∧
      GrownOnly False (callTime now) h h' ∧ PublicUdpOn m u' h' ∧
      ∀ hd, o = some hd → hd.len.val ≤ Udp.maxLength ∧ hd.len.val = hd.requested.payload.val ∧
        (∀ out : Slice U8, out.length = hd.len.val → ∃ u'' out',
          (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.emit u' now out =
            ok (u'', out') ∧ out'.length = hd.len.val ∧
          PublicUdpOn m u'' (h' ++ [.down (.unit hd.requested out'.val)])) ∧
        (∀ why, ∃ u'',
          (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.unsent u' now why = ok u'' ∧
          PublicUdpOn m u'' (h' ++ [.down (.request hd.requested), .unsent why])) ∧
        ∃ u'', (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.deferred u' now =
            ok u'' ∧ PublicUdpOn m u'' (h' ++ [.deferred (callTime now)]) := by
  obtain ⟨o, u', ran, after, ready⟩ := since_prepared since now
  refine ⟨o, u', h, ran, ⟨0, by simp, .inl rfl⟩, after, fun hd some_ => ?_⟩
  have prepared := ready hd some_
  obtain ⟨next, log, accepted, ends, owing, run, logged, crossing, written, bootstraps, noUdpCall, carried⟩ :=
    after.carried
  obtain ⟨small, payload, _⟩ := prepared.request
  refine ⟨small, payload.symm, fun out size => ?_, fun why => ?_, ?_⟩
  · obtain ⟨u'', wire, emitted, length, step⟩ :=
      carried.emit p.storage.udpLayer m.base.udpLayer.send_facts prepared now size
    exact ⟨u'', wire, emitted, length, step.on run logged crossing written bootstraps noUdpCall⟩
  · obtain ⟨u'', unsent, step⟩ := carried.unsent p.storage.udpLayer m.base.udpLayer.send_facts prepared now why
    exact ⟨u'', unsent, step.on run logged crossing written bootstraps noUdpCall⟩
  · obtain ⟨u'', deferred, step⟩ := carried.deferred p.storage.udpLayer prepared now
    exact ⟨u'', deferred, step.on run logged crossing written bootstraps noUdpCall⟩

/-- The wait clause of `PublicUdpLawfulSince`. -/
theorem publicUdp_waiting {u₀ u : Udp p.UM p.U p.P p.Rows p.Addr} {h₀ h : List PublicUdpHistoryItem} {now : U64}
    {hd : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} (token : U64) (start : PublicUdpOn m u₀ h₀)
    (prepare : (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.prepare u₀ now =
      ok (some hd, u)) (v6 : ∃ a, hd.requested.destination = .V6 a) (since : PublicUdpOn m u h) :
    ∃ w d, (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.waiting_for_v6 u token =
        ok w ∧
      (StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst).LayerInst.deferred w now = ok d ∧
      PublicUdpOn m d (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, ran, _, ready⟩ := since_prepared start now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans prepare)
  obtain ⟨next, log, accepted, ends, owing, run, logged, crossing, written, bootstraps, noUdpCall, carried⟩ :=
    since.carried
  obtain ⟨w, d, waiting, deferred, step⟩ := carried.waiting p.storage.udpLayer (ready hd rfl) v6 now token
  exact ⟨w, d, waiting, deferred, step.on run logged crossing written bootstraps noUdpCall⟩

#print axioms publicUdp_prepare
#print axioms publicUdp_waiting

end StackGlue.Poll
