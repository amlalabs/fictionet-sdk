import StackProofs.Top.Glue.PollUdpRetainedBundleArrive
import UdpLayer.Step.Close
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Step.Boot

/-! Ordinary `ToUdp` calls (`Query`, `Close`, `Receive`, `EndBootstrap`, and
`PermitBootstrap`) on `RetainedUdpBundleState` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedOrdinaryCalls

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsCl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem sameNonTx_none_any {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (i : Usize) :
    (uRowsCl mem).row r1 i = ok none ↔ (uRowsCl mem).row r2 i = ok none := by
  by_cases hlt : i.val < n.val
  · exact hSame.none_iff i hlt
  · have hge : n.val ≤ i.val := Nat.le_of_not_gt hlt
    rw [rows.past r1 n i hSame.count1 hge, rows.past r2 n i hSame.count2 hge]

theorem sameNonTx_some_any_right {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) {i : Usize} {s2 : Socket U P}
    (h2 : (uRowsCl mem).row r2 i = ok (some s2)) :
    i.val < n.val ∧ ∃ s1, (uRowsCl mem).row r1 i = ok (some s1) ∧ NonTxEq s1 s2 := by
  have hlt : i.val < n.val := by
    by_contra hge
    rw [rows.past r2 n i hSame.count2 (Nat.le_of_not_gt hge)] at h2
    cases Library.ok_inj h2
  exact ⟨hlt, hSame.row_some_of_right rows hlt h2⟩

/-- Shared helper lifting `HostAnswer` ordinary calls (`Close`, `Query`,
`Receive`, `EndBootstrap`) from the empty-tx shadow `Sim` back onto
`RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.host_call_shadow {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s next next0 : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    {request : Qy} {answer : An} {event : Udp.Host.Event Msg} {reply : Udp.Host.Result Msg}
    {after0 : Udp.Host.Run}
    (effect : HostAnswer mem (cfgWithLive c₀ q.live) q.res.udp.host event reply after0.host answer next0 after0
      (ups (projectUdpHistory h)) n)
    (noEnd : ∀ p, event = .permitBootstrap p → reply = .bootstrap .permitted → False)
    (fact : (Udp.Host.Ev.step event reply).Factual (effectiveConfigFacts facts₀ c₀ q.live) q.res.udp)
    (sending0 : after0.sending = []) (errors : after0.errors = q.res.udp.errors)
    (ephemeral : after0.ephemeralBinds =
      Udp.Host.nextEphemeralBinds (Message := Msg) q.res.udp.ephemeralBinds event reply)
    (readCall : (Udp.Host.Ev.step event reply).above = [callOf (ups (projectUdpHistory h)) request])
    (reads : (Udp.Host.Ev.step event reply).below = [])
    (writes : (Udp.Host.Ev.step event reply).down = [])
    (replies : (Udp.Host.Ev.step event reply).up = [.result reply])
    (hSame : SameNonTxRows mem n next.rows next0.rows)
    (hSendQ : SameSendQueues mem s.rows next.rows)
    (hCfg : next.source4 = next0.source4 ∧ next.source6 = next0.source6 ∧
      next.size4_max = next0.size4_max ∧ next.size6_max = next0.size6_max ∧
      next.addresses = next0.addresses ∧ next.send_error = next0.send_error ∧
      next.send_error_at = next0.send_error_at ∧ next.bootstrap = next0.bootstrap ∧
      next.ephemeral_key = next0.ephemeral_key ∧ next.ephemeral_binds = next0.ephemeral_binds) :
    RetainedUdpBundleState mem c₀ facts₀ n next
      (l ++ [.configured (.pull (.base (.ordinary (.step event reply))))])
      (h ++ [.above (.call (.inl request)), .up (.answer (.inl answer))])
      { q with res := { q.res with udp := { after0 with sending := q.res.udp.sending } } } tagged ∧
    ({ q with res := { q.res with udp := { after0 with sending := q.res.udp.sending } } } : RunWithConfig).live = q.live ∧
    Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [.configured (.pull (.base (.ordinary (.step event reply))))]
      { q with res := { q.res with udp := { after0 with sending := q.res.udp.sending } } } ∧
    ∀ e ∈ [RetainedUdpEvent.configured (.pull (.base (.ordinary (.step event reply))))], e.Plain := by
  let after : Udp.Host.Run := { after0 with sending := q.res.udp.sending }
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp (.step event reply) after :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by subst event; cases readCall
        unreachable := fun _ _ _ eq => by subst event; cases readCall
        step := effect.step
        sending := (Udp.Host.sending_after_eq_self noEnd _).symm
        errors := errors
        ephemeral_binds := ephemeral }
  have step : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.ordinary (.step event reply)) { q.res with udp := after } :=
    ⟨st.body.agrees, st.body.agrees, fact, ordinary, (Udp.Host.pending_after_eq_self noEnd _).symm⟩
  have run' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary (.step event reply)))))
      { q with res := { q.res with udp := after } } from ⟨rfl, step⟩)
  let xs : List UdpPullHistoryItem := [.above (.call (.inl request)), .up (.answer (.inl answer))]
  have kept' := kept_append_retained_base_events (events := [.ordinary (.step event reply)]) (step := xs)
    st.kept ⟨_, run'⟩
    (by change (Udp.Host.Ev.step event reply).below.map Sum.inl ++ [] = []; rw [reads]; rfl)
    (by
      change ((Udp.Host.Ev.step event reply).above ++ []).map Sum.inl =
        [udpPullReading.above (ups h) (.call (.inl request))]
      rw [List.append_nil, readCall, List.map_singleton, udpPullReading_above_call_inl])
    (by
      change List.Forall₂ udpPullReading.up [.answer (.inl answer)]
        (((Udp.Host.Ev.step event reply).up ++ []).map Sum.inl)
      rw [replies, List.append_nil, List.map_singleton]
      exact .cons ((udpReading_up_iff (.answer answer) (.result reply)).2 effect.answer) .nil)
    (by change List.Forall₂ udpPullReading.down [] ((Udp.Host.Ev.step event reply).down ++ []); rw [writes]; exact .nil)
  have sim0' : Sim mem (cfgWithLive c₀ q.live) next0 { after with sending := [] }
      (ups (projectUdpHistory (h ++ xs))) n := by
    have hEq : { after with sending := ([] : List Udp.Host.Taken) } = after0 := by
      cases after0; simp only [after] at *; simp only [Udp.Host.Run.mk.injEq, true_and, and_true]; exact sending0.symm
    rw [hEq, projectUdpHistory_append, ups_append]; exact effect.sim
  have body' := st.body.of_nonTxSim rows sim0' hSame hSendQ rfl hCfg
  exact ⟨⟨run', kept', body', st.slotSound.ordinary step (fun _ hc => by cases hc)⟩, rfl,
    RetainedUdpEvent.went_one ⟨rfl, step⟩ trivial⟩

/-- `ToUdp.Query` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.query {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (lf : LayerFactsOf c₀ facts₀) (now : U64)
    (query : fictionet_interface_datagrams.Query fictionet_core.addresses.Address) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Query query) out = ok (x, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Query query, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨x, next0, native⟩ := query_sim mem st.body.config.cfg_ok sim0 now query out
  obtain ⟨_, effect⟩ := native.after
  have called := native.returns
  unfold Udp.call at called
  obtain ⟨rAns, hrAns, recorded⟩ := Library.bind_eq_ok.mp called
  obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj recorded)
  have hQueryEq : Udp.query mem s query = Udp.query mem { s with rows := r0 } query := rfl
  have hCall : Udp.call mem s now (.Query query) out = ok (some (.Reply rAns), s, out) := by
    change (do
      let reply ← Udp.query mem s query
      ok (some (fictionet_interface_datagrams_with_ports.FromUdp.Reply reply), s, out)) =
        ok (some (fictionet_interface_datagrams_with_ports.FromUdp.Reply rAns), s, out)
    rw [hQueryEq, hrAns, bind_ok]
  exact ⟨some (.Reply rAns), s, _, _, hCall,
    st.host_call_shadow rows effect (fun _ hc _ => by cases hc) lfLive.host.symm
      rfl rfl rfl rfl rfl rfl rfl hSame0 (SameSendQueues.refl rows s.rows)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `ToUdp.Close` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.close {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Close hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨x, next0, native⟩ := close_sim mem rows sim0 now hd out
  obtain ⟨host, effect⟩ := native.after
  have hCall0 := native.returns
  obtain ⟨o0, back0, acc0⟩ := rows.law.agree r0 hd
  obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows hd
  cases o0 with
  | none =>
    have hN1 := (sameNonTx_none_any rows hSame0 hd).mpr acc0.row
    rw [acc1.row] at hN1; obtain rfl := Library.ok_inj hN1
    have hB0 := rows.none_back r0 hd back0 acc0.row_mut
    have hB1 := rows.none_back s.rows hd back1 acc1.row_mut
    simp only [Udp.call, acc0.row_mut, bind_ok, uncurry_apply_pair, hB0] at hCall0
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hCall0)
    have hCall : Udp.call mem s now (.Close hd) out = ok (some (.Closed hd), s, out) := by
      simp only [Udp.call, acc1.row_mut, bind_ok, uncurry_apply_pair, hB1]
    exact ⟨some (.Closed hd), s, _, _, hCall,
      st.host_call_shadow rows (event := .close (handlePort (ups (projectUdpHistory h)) hd))
        (reply := .closed) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame0
        (SameSendQueues.refl rows s.rows) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | some s2 =>
    obtain ⟨hLt, s1, h1, hEq⟩ := sameNonTx_some_any_right rows hSame0 acc0.row
    rw [acc1.row] at h1; obtain rfl := Library.ok_inj h1
    simp only [Udp.call, acc0.row_mut, UdpQueue.close_eq, bind_ok, uncurry_apply_pair] at hCall0
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hCall0)
    let s1' := UdpQueue.closed s1
    let s2' := UdpQueue.closed s2
    have hCall : Udp.call mem s now (.Close hd) out = ok (some (.Closed hd), { s with rows := back1 (some s1') }, out) := by
      simp only [Udp.call, acc1.row_mut, UdpQueue.close_eq, bind_ok, uncurry_apply_pair, s1']
    have hw0 := rows.law.write r0 hd s2 back0 acc0.row_mut s2'
    have hw1 := rows.law.write s.rows hd s1 back1 acc1.row_mut s1'
    have hSame' : SameNonTxRows mem n (back1 (some s1')) (back0 (some s2')) :=
      ⟨hw1.count.trans hSame0.count1, hw0.count.trans hSame0.count2,
       fun j hj => by
         rw [hw1.rows j, hw0.rows j]
         by_cases he : j = hd
         · subst he; simp
         · rw [ite_eq_right he, ite_eq_right he]; exact hSame0.none_iff j hj,
       fun j sa sb hj ha hb => by
         rw [hw1.rows j] at ha; rw [hw0.rows j] at hb
         by_cases he : j = hd
         · subst he; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb
           subst sa; subst sb
           exact ⟨rfl, rfl, rfl, by simp [s1', s2', hEq.rx], hEq.deferred, rfl, hEq.wait_v6, rfl, rfl⟩
         · rw [ite_eq_right he] at ha; rw [ite_eq_right he] at hb
           exact hSame0.some_eq j sa sb hj ha hb⟩
    exact ⟨some (.Closed hd), { s with rows := back1 (some s1') }, _, _, hCall,
      st.host_call_shadow rows (event := .close (handlePort (ups (projectUdpHistory h)) hd))
        (reply := .closed) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame'
        (SameSendQueues.write rows acc1.row acc1.row_mut rfl rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

private theorem socket_receive_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    {s1 s2 s2' : Socket U P} {hd : Usize} {out out' : Slice U8}
    {res : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (hEq : NonTxEq s1 s2)
    (hRecv : Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 hd out =
      ok (res, s2', out')) :
    ∃ s1', Socket.receive mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 hd out =
        ok (res, s1', out') ∧
      NonTxEq s1' s2' ∧ s1'.tx = s1.tx ∧ s1'.wait_v6 = s1.wait_v6 := by
  have hCopied : ∀ m, Socket.copied mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 hd m =
      Socket.copied mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 hd m := fun m => by
    unfold Socket.copied; rw [hEq.receive_port_eq, hEq.port]
  unfold Socket.receive at hRecv ⊢
  rw [hEq.rx]
  obtain ⟨o, ho, h1⟩ := Library.bind_ok_inv hRecv
  rw [ho, bind_ok]
  cases o with
  | none =>
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
    exact ⟨s1, rfl, hEq, rfl, rfl⟩
  | some m =>
    by_cases hgt : m.len > Slice.len out
    · simp only [hgt, ↓reduceIte] at h1 ⊢
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
      exact ⟨s1, rfl, hEq, rfl, rfl⟩
    · simp only [hgt, ↓reduceIte] at h1 ⊢
      rw [hCopied m]
      obtain ⟨up, hup, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨run, hrun, h3⟩ := Library.bind_ok_inv h2
      obtain ⟨opts, hopts, h4⟩ := Library.bind_ok_inv h3
      rw [hup, bind_ok, hrun, bind_ok, hopts, bind_ok]
      by_cases hogt : opts > Slice.len run
      · simp only [hogt, ↓reduceIte] at h4 ⊢
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
        exact ⟨s1, rfl, hEq, rfl, rfl⟩
      · simp only [hogt, ↓reduceIte] at h4 ⊢
        obtain ⟨d, hd', h5⟩ := Library.bind_ok_inv h4
        obtain ⟨⟨sA, wbA⟩, hA, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨sB, hB, h7⟩ := Library.bind_ok_inv h6
        obtain ⟨sC, hC, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨⟨sD, wbD⟩, hD, h9⟩ := Library.bind_ok_inv h8
        obtain ⟨sE, hE, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨sF, hF, h11⟩ := Library.bind_ok_inv h10
        obtain ⟨qRx, hqRx, h12⟩ := Library.bind_ok_inv h11
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h12)
        refine ⟨{ s1 with rx := qRx }, ?_,
          ⟨hEq.port, hEq.address, hEq.remote, rfl, hEq.deferred, hEq.bootstrap,
           hEq.wait_v6, hEq.checked4, hEq.checked6⟩, rfl, rfl⟩
        simp only [hd', hA, hB, hC, hD, hE, hF, hqRx, bind_ok, uncurry_apply_pair]

/-- `ToUdp.Receive` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.receive {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' q' es,
      Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Receive hd, out))), .up (.answer (.inl (x, out')))]) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨x, next0, out', native⟩ := receive_sim mem rows sim0 now hd out
  obtain ⟨reply, host, effect, _⟩ := native.after
  have hCall0 := native.returns
  obtain ⟨o0, back0, acc0⟩ := rows.law.agree r0 hd
  obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows hd
  cases o0 with
  | none =>
    have hN1 := (sameNonTx_none_any rows hSame0 hd).mpr acc0.row
    rw [acc1.row] at hN1; obtain rfl := Library.ok_inj hN1
    have hB0 := rows.none_back r0 hd back0 acc0.row_mut
    have hB1 := rows.none_back s.rows hd back1 acc1.row_mut
    simp only [Udp.call, acc0.row_mut, bind_ok, uncurry_apply_pair, hB0] at hCall0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hCall0)
    have hCall : Udp.call mem s now (.Receive hd) out = ok (some (.Received hd none), s, out) := by
      simp only [Udp.call, acc1.row_mut, bind_ok, uncurry_apply_pair, hB1]
    exact ⟨some (.Received hd none), s, out, _, _, hCall,
      st.host_call_shadow rows (event := .receive (handlePort (ups (projectUdpHistory h)) hd) (some out.length))
        (reply := reply) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame0
        (SameSendQueues.refl rows s.rows) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | some s2 =>
    obtain ⟨hLt, s1, h1, hEq⟩ := sameNonTx_some_any_right rows hSame0 acc0.row
    rw [acc1.row] at h1; obtain rfl := Library.ok_inj h1
    simp only [Udp.call, acc0.row_mut, bind_ok, uncurry_apply_pair] at hCall0
    obtain ⟨⟨res, s2', out2⟩, hRecv0, hEnd⟩ := Library.bind_ok_inv hCall0
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hEnd)
    obtain ⟨s1', hRecv1, hEq', hTxEq, hW6Eq⟩ := socket_receive_sameNonTx hEq hRecv0
    have hCall : Udp.call mem s now (.Receive hd) out = ok (res, { s with rows := back1 (some s1') }, out') := by
      simp only [Udp.call, acc1.row_mut, bind_ok, uncurry_apply_pair, hRecv1]
    have hw0 := rows.law.write r0 hd s2 back0 acc0.row_mut s2'
    have hw1 := rows.law.write s.rows hd s1 back1 acc1.row_mut s1'
    have hSame' : SameNonTxRows mem n (back1 (some s1')) (back0 (some s2')) :=
      ⟨hw1.count.trans hSame0.count1, hw0.count.trans hSame0.count2,
       fun j hj => by
         rw [hw1.rows j, hw0.rows j]
         by_cases he : j = hd
         · subst he; simp
         · rw [ite_eq_right he, ite_eq_right he]; exact hSame0.none_iff j hj,
       fun j sa sb hj ha hb => by
         rw [hw1.rows j] at ha; rw [hw0.rows j] at hb
         by_cases he : j = hd
         · subst he; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb
           subst sa; subst sb; exact hEq'
         · rw [ite_eq_right he] at ha; rw [ite_eq_right he] at hb
           exact hSame0.some_eq j sa sb hj ha hb⟩
    exact ⟨res, { s with rows := back1 (some s1') }, out', _, _, hCall,
      st.host_call_shadow rows (event := .receive (handlePort (ups (projectUdpHistory h)) hd) (some out.length))
        (reply := reply) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame'
        (SameSendQueues.write rows acc1.row acc1.row_mut hTxEq hW6Eq)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- `ToUdp.EndBootstrap` on `RetainedUdpBundleState`. -/
theorem RetainedUdpBundleState.end_bootstrap {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.EndBootstrap hd) out = ok (x, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.EndBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨x, next0, native⟩ := end_sim mem rows sim0 now hd out
  obtain ⟨host, effect, _⟩ := native.after
  have hCall0 := native.returns
  obtain ⟨o0, back0, acc0⟩ := rows.law.agree r0 hd
  obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows hd
  cases o0 with
  | none =>
    have hN1 := (sameNonTx_none_any rows hSame0 hd).mpr acc0.row
    rw [acc1.row] at hN1; obtain rfl := Library.ok_inj hN1
    have hB0 := rows.none_back r0 hd back0 acc0.row_mut
    have hB1 := rows.none_back s.rows hd back1 acc1.row_mut
    simp only [Udp.call, Udp.end_bootstrap, acc0.row_mut, bind_ok, uncurry_apply_pair, hB0] at hCall0
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hCall0)
    have hCall : Udp.call mem s now (.EndBootstrap hd) out = ok (some (.Bootstrap hd .Ended), s, out) := by
      simp only [Udp.call, Udp.end_bootstrap, acc1.row_mut, bind_ok, uncurry_apply_pair, hB1]
    exact ⟨some (.Bootstrap hd .Ended), s, _, _, hCall,
      st.host_call_shadow rows (event := .endBootstrap (handlePort (ups (projectUdpHistory h)) hd))
        (reply := .bootstrap .ended) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame0
        (SameSendQueues.refl rows s.rows) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | some s2 =>
    obtain ⟨hLt, s1, h1, hEq⟩ := sameNonTx_some_any_right rows hSame0 acc0.row
    rw [acc1.row] at h1; obtain rfl := Library.ok_inj h1
    simp only [Udp.call, Udp.end_bootstrap, acc0.row_mut, bind_ok, uncurry_apply_pair] at hCall0
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hCall0)
    let s1' : Socket U P := { s1 with bootstrap := .Off }
    let s2' : Socket U P := { s2 with bootstrap := .Off }
    have hCall : Udp.call mem s now (.EndBootstrap hd) out =
        ok (some (.Bootstrap hd .Ended), { s with rows := back1 (some s1') }, out) := by
      simp only [Udp.call, Udp.end_bootstrap, acc1.row_mut, bind_ok, uncurry_apply_pair, s1']
    have hw0 := rows.law.write r0 hd s2 back0 acc0.row_mut s2'
    have hw1 := rows.law.write s.rows hd s1 back1 acc1.row_mut s1'
    have hSame' : SameNonTxRows mem n (back1 (some s1')) (back0 (some s2')) :=
      ⟨hw1.count.trans hSame0.count1, hw0.count.trans hSame0.count2,
       fun j hj => by
         rw [hw1.rows j, hw0.rows j]
         by_cases he : j = hd
         · subst he; simp
         · rw [ite_eq_right he, ite_eq_right he]; exact hSame0.none_iff j hj,
       fun j sa sb hj ha hb => by
         rw [hw1.rows j] at ha; rw [hw0.rows j] at hb
         by_cases he : j = hd
         · subst he; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb
           subst sa; subst sb
           exact ⟨hEq.port, hEq.address, hEq.remote, hEq.rx, hEq.deferred, rfl,
             hEq.wait_v6, hEq.checked4, hEq.checked6⟩
         · rw [ite_eq_right he] at ha; rw [ite_eq_right he] at hb
           exact hSame0.some_eq j sa sb hj ha hb⟩
    exact ⟨some (.Bootstrap hd .Ended), { s with rows := back1 (some s1') }, _, _, hCall,
      st.host_call_shadow rows (event := .endBootstrap (handlePort (ups (projectUdpHistory h)) hd))
        (reply := .bootstrap .ended) (after0 := { q.res.udp with host, sending := [] }) effect
        (fun _ hc _ => by cases hc) trivial rfl rfl rfl rfl rfl rfl rfl hSame'
        (SameSendQueues.write rows acc1.row acc1.row_mut rfl rfl)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩


end RetainedOrdinaryCalls

#print axioms RetainedUdpBundleState.host_call_shadow
#print axioms RetainedUdpBundleState.query
#print axioms RetainedUdpBundleState.close
#print axioms RetainedUdpBundleState.receive
#print axioms RetainedUdpBundleState.end_bootstrap

end StackGlue.Poll
