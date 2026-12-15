import StackProofs.Top.Glue.PollUdpConfiguredStable
import UdpLayer.Step.Prepare
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import UdpLayer.Step.Deferred
import UdpLayer.Step.Wake
import UdpLayer.Top.ResolutionRemove
import RfcFormUdp.ResolutionIpv4
import LayerDeferred

/-! Native UDP egress, deferral, unblock, wake, and `MeetsRfc.prepare`
proofs on the steady-state evolving-configuration relation
`UdpConfiguredStable` / `UdpConfiguredStableRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredEgress

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsEg (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- IPv4 packets never acquire an IPv6 resolution marker in any
`udpConfiguredForm` run. -/
theorem ipv4SendsReady_of_configured_run {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l : List UdpConfiguredEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l q) :
    Udp.Host.Ipv4SendsReady q.res.pending := by
  induction run with
  | nil hinit =>
    rw [hinit.2]
    intro _ hm
    cases hm
  | snoc _ hstep ih =>
    rename_i l' q1 ev q2
    cases ev with
    | pull pe =>
      cases pe with
      | base _ => exact Udp.Host.ResolutionEvent.ipv4_ready hstep.2 ih
      | reportPull _ => dsimp only [UdpConfiguredEvent.step] at hstep; subst hstep; exact ih
    | configure _ => dsimp only [UdpConfiguredEvent.step] at hstep; subst hstep; exact ih

private theorem send_at_occurrence_cfg {facts : Udp.Host.Facts} {q : Udp.Host.RunWithResolution}
    {udp : Udp.Host.Run} {f : Udp.Host.SendFacts} {request : Udp.Host.SendRequest}
    {source : Option Udp.Host.Address} {unit : Udp.Host.IpSend}
    {earlier later : List Udp.Host.PendingSend} {packet : Udp.Host.PendingSend}
    (agrees : q.agrees) (position : q.pending = earlier ++ packet :: later)
    (key : packet.taken = ⟨request, source, false⟩) (pending : packet.resolution.isFailed = false)
    (fact : (Udp.Host.Ev.send f request source unit : Udp.Host.Ev Msg).Factual facts q.udp)
    (step : Udp.Host.RunAtSend (Message := Msg) q.udp f request source unit udp) :
    Udp.Host.ResolutionEvent.step (Message := Msg) facts q (.ordinary (.send f request source unit))
      { udp := { udp with sending := (earlier ++ later).map Udp.Host.PendingSend.taken }
        pending := earlier ++ later } := by
  have kreq : packet.request = request := congrArg Udp.Host.Taken.req key
  have ksrc : packet.reportedSource = source := congrArg Udp.Host.Taken.source key
  have kend : packet.ended = false := congrArg Udp.Host.Taken.ended key
  refine ⟨agrees, rfl, fact, Udp.Host.runStep_send_iff.mpr
    { step with held := ⟨earlier.map Udp.Host.PendingSend.taken,
                          later.map Udp.Host.PendingSend.taken, ?_, List.map_append⟩ },
    earlier, packet, later, position,
    (by simp [Udp.Host.PendingSend.requestAndSource, kreq, ksrc]), kend, pending, rfl⟩
  rw [← agrees, position, List.map_append, List.map_cons, key]

private theorem UdpConfiguredStable.remove_head {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l l' : List UdpConfiguredEvent} {h h' : List UdpPullHistoryItem}
    {q q' : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {i : Usize} {socket : Socket U P} {earlier later : List (Usize × Udp.Host.PendingSend)}
    {packet : Udp.Host.PendingSend}
    (split : tagged = earlier ++ (i, packet) :: later)
    (noEarlier : pendingAtRow i earlier = [])
    (read : ∀ j, (uRowsEg mem).row next.rows j =
      if j = i then ok (some socket) else (uRowsEg mem).row s.rows j)
    (reset : socket.wait_v6 = .None)
    (run' : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l' q')
    (kept' : Kept (udpConfiguredForm facts₀ c₀) udpPullReading l' h')
    (sim' : Sim mem (cfgWithLive c₀ q'.live) next q'.res.udp (ups (projectUdpHistory h')) n)
    (agrees' : q'.res.agrees) (pending' : (earlier ++ later).map Prod.snd = q'.res.pending)
    (fifo' : ∀ j new, j.val < n.val → (uRowsEg mem).row next.rows j = ok (some new) →
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        (cfgWithLive c₀ q'.live) q'.res.udp (ups (projectUdpHistory h')) j new
        ((pendingAtRow j (earlier ++ later)).map Udp.Host.PendingSend.taken))
    (slot' : q'.res.ReportSlotSound) :
    UdpConfiguredStable mem c₀ facts₀ n next l' h' q' (earlier ++ later) := by
  have queues (j : Usize) := pendingAtRow_drop_head (j := j) split noEarlier
  refine ⟨run', kept', sim'.config.send_error, ⟨sim', agrees', pending', ?_, fifo', ?_, ?_, ?_⟩, slot'⟩
  · intro j new within slot nonempty
    change ∃ entry, (pendingAtRow j (earlier ++ later)).head? = some entry ∧
      HeadResolution new.wait_v6 entry.resolution
    by_cases selected : j = i
    · subst j
      have queued := fifo' i new within slot
      rw [read i, ite_eq_left rfl] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      cases atHead : pendingAtRow i (earlier ++ later) with
      | nil =>
        rw [atHead, List.map_nil] at queued
        obtain ⟨_, _, _, tx⟩ := queued.tx
        cases tx.sends
        exact (nonempty (UScalar.eq_of_val_eq tx.view.len)).elim
      | cons fresh _ =>
        have member : fresh ∈ (pendingAtRow i tagged).drop 1 := by
          rw [← (queues i).trans (ite_eq_left rfl), atHead]
          exact List.mem_cons_self
        exact ⟨fresh, rfl, by rw [reset, st.body.tailsReady i fresh member]; exact HeadResolution.ready⟩
    · rw [read j, ite_eq_right selected] at slot
      rw [queues, ite_eq_right selected]
      exact st.body.heads j new within slot nonempty
  · intro j p member
    rw [queues] at member
    split at member
    · exact st.body.tailsReady j p (List.mem_of_mem_drop member)
    · exact st.body.tailsReady j p member
  · intro entry member
    have original : entry ∈ tagged := by
      rw [split]
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    obtain ⟨within, old, slot⟩ := st.body.tagPresent entry original
    refine ⟨within, ?_⟩
    rw [read entry.1]
    by_cases selected : entry.1 = i
    · rw [ite_eq_left selected]; exact ⟨_, rfl⟩
    · rw [ite_eq_right selected]; exact ⟨old, slot⟩
  · intro j new within slot empty
    rw [read j] at slot
    by_cases selected : j = i
    · rw [ite_eq_left selected] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact reset
    · rw [ite_eq_right selected] at slot
      exact st.body.emptyReady j new within slot empty

private theorem UdpConfiguredStable.consumed_send {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {udp : Udp.Host.Run} {request : Udp.Host.SendRequest}
    {source : Option Udp.Host.Address} {ended : Bool} {update : WaitV6 → WaitV6}
    {g : Nat → List Udp.Host.Taken}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
    (consumed : ConsumedSend mem (cfgWithLive c₀ q.live) s next q.res.udp udp
      (ups (projectUdpHistory h)) n g request source ended update)
    (sim : Sim mem (cfgWithLive c₀ q.live) next udp (ups (projectUdpHistory h)) n)
    (reset : ∀ i sock, i.val < n.val → (uRowsEg mem).row s.rows i = ok (some sock) →
      g i.val = ⟨request, source, ended⟩ :: (g i.val).drop 1 → update sock.wait_v6 = .None) :
    ∃ earlier packet later,
      q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd ∧
      packet.taken = ⟨request, source, ended⟩ ∧
      let tagged' := earlier ++ later
      let after : RunWithConfig :=
        { res := { udp := { udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
                   pending := tagged'.map Prod.snd }
          live := q.live }
      ∀ l' h', (∀ i, handlePort (ups (projectUdpHistory h')) i = handlePort (ups (projectUdpHistory h)) i) →
        Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) l' after →
        Kept (udpConfiguredForm facts₀ c₀) udpPullReading l' h' →
        after.res.ReportSlotSound →
        UdpConfiguredStable mem c₀ facts₀ n next l' h' after tagged' := by
  obtain ⟨i, old, new, remain, pre, post, inside, row, read, wait, first, beforeSends, afterSends, rowView⟩ :=
    consumed
  have physical : pendingAtRow i tagged ≠ [] := by
    intro empty
    rw [canonical i, empty, List.map_nil] at first
    cases first
  obtain ⟨packet, head⟩ : ∃ packet, (pendingAtRow i tagged).head? = some packet := by
    cases queue : pendingAtRow i tagged with
    | nil => exact (physical queue).elim
    | cons hd _ => exact ⟨hd, rfl⟩
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  have pending : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, split, List.map_append, List.map_cons]
  have actualHead : pendingAtRow i tagged = packet :: pendingAtRow i later := by
    rw [split]
    simp only [pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
    change pendingAtRow i earlier ++ packet :: pendingAtRow i later = _
    rw [noEarlier]; rfl
  have identified := first
  rw [canonical i, actualHead, List.map_cons] at identified
  have pair : packet.taken = ⟨request, source, ended⟩ := (List.cons.inj identified).1
  have tail : (pendingAtRow i later).map Udp.Host.PendingSend.taken = remain :=
    (List.cons.inj identified).2
  refine ⟨earlier, packet, later, pending, pair, ?_⟩
  intro tagged' after l' h' up run' kept' slot'
  have permutation : udp.sending.Perm after.res.udp.sending := by
    rw [afterSends]
    apply (List.perm_cons ⟨request, source, ended⟩).1
    have actual := List.perm_middle (a := ⟨request, source, ended⟩) (l₁ := pre) (l₂ := post)
    have exactPosition := List.perm_middle (a := packet.taken)
      (l₁ := (earlier.map Prod.snd).map Udp.Host.PendingSend.taken)
      (l₂ := (later.map Prod.snd).map Udp.Host.PendingSend.taken)
    rw [← beforeSends] at actual
    rw [pair] at exactPosition
    have atPosition : q.res.udp.sending =
        (earlier.map Prod.snd).map Udp.Host.PendingSend.taken ++
          ⟨request, source, ended⟩ :: (later.map Prod.snd).map Udp.Host.PendingSend.taken := by
      rw [← st.body.agrees, pending, List.map_append, List.map_cons, pair]
    rw [← atPosition] at exactPosition
    simpa only [after, tagged', List.map_append] using actual.symm.trans exactPosition
  have clean : new.wait_v6 = .None := by
    rw [wait]
    apply reset i old inside row
    rw [first]; rfl
  have nextSim : Sim mem (cfgWithLive c₀ after.live) next after.res.udp (ups (projectUdpHistory h')) n :=
    sim_ups (sim_sending_perm sim permutation) up
  refine st.remove_head split noEarlier read clean run' kept' nextSim rfl rfl ?_ slot'
  intro j sock within slot
  have row' := rowView.1 j sock within slot
  rw [pendingAtRow_drop_head split noEarlier]
  by_cases selected : j = i
  · subst j
    rw [ite_eq_left rfl, actualHead]
    simpa only [↓reduceIte, List.drop_succ_cons, List.drop_zero, tail] using
      row_congr (q' := after.res.udp) row' rfl (up i)
  · have distinct : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
    rw [ite_eq_right selected, ← canonical]
    simpa only [ite_eq_right distinct] using row_congr (q' := after.res.udp) row' rfl (up j)

private theorem UdpConfiguredStable.with_deferral_flags {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem))
    (sim' : Sim mem (cfgWithLive c₀ q.live) next q.res.udp (ups (projectUdpHistory h)) n)
    (deferred : Usize → Socket U P → Bool)
    (sees : ∀ i, i.val < n.val →
      (uRowsEg mem).row next.rows i = (do
        let row ← (uRowsEg mem).row s.rows i
        ok (row.map fun sock => { sock with deferred := deferred i sock }))) :
    UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  have original {i nextSock} (inside : i.val < n.val)
      (slot : (uRowsEg mem).row next.rows i = ok (some nextSock)) :
      ∃ sock, (uRowsEg mem).row s.rows i = ok (some sock) ∧
        nextSock = { sock with deferred := deferred i sock } := by
    obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
    rw [sees i inside, access.row, bind_ok] at slot
    cases old with
    | none => cases Library.ok_inj slot
    | some sock => exact ⟨sock, access.row, (Option.some.inj (Library.ok_inj slot)).symm⟩
  refine ⟨st.run, st.kept, sim'.config.send_error,
    ⟨sim', st.body.agrees, st.body.queueMap, ?_, ?_, st.body.tailsReady, ?_, ?_⟩, st.slotSound⟩
  · intro i sock inside slot waiting
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact st.body.heads i before inside read waiting
  · intro i sock inside slot
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact row_deferred_congr (st.body.fifo i before inside read) (deferred i before)
  · intro entry present
    obtain ⟨inside, sock, read⟩ := st.body.tagPresent entry present
    refine ⟨inside, { sock with deferred := deferred entry.1 sock }, ?_⟩
    rw [sees entry.1 inside, read, bind_ok, Option.map_some]
  · intro i sock inside slot empty
    obtain ⟨before, read, rfl⟩ := original inside slot
    exact st.body.emptyReady i before inside read empty

private theorem UdpConfiguredStable.ipv4_marker {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {i : Usize} {sock : Socket U P} {packet : Udp.Host.PendingSend}
    (inside : i.val < n.val) (read : (uRowsEg mem).row s.rows i = ok (some sock))
    (head : (pendingAtRow i tagged).head? = some packet)
    (ipv4 : packet.request.destination.isV4 = true) : sock.wait_v6 = .None := by
  by_cases empty : sock.tx.len = 0#usize
  · exact st.body.emptyReady i sock inside read empty
  · obtain ⟨other, selected, status⟩ := st.body.heads i sock inside read empty
    obtain rfl := (Option.some.inj (selected.symm.trans head)).symm
    have member : packet ∈ q.res.pending := by
      obtain ⟨earlier, later, split, _, _⟩ := pendingAtRow_head_position head
      rw [← st.body.queueMap, split, List.map_append, List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have ready := ipv4SendsReady_of_configured_run st.run packet member ipv4
    rw [ready] at status
    generalize sock.wait_v6 = marker at status ⊢
    cases status
    rfl

/-- Native `Layer.prepare` preserves `UdpConfiguredStable` with zero RFC events. -/
theorem UdpConfiguredStable.prepare {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsEg mem)) (now : U64) :
    ∃ header next, PrepareOut mem s now (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h)) n header next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  obtain ⟨header, next, prepared⟩ := prepare_sim mem hM rows st.body.sim now
  exact ⟨header, next, prepared, st.selected rows prepared.sim prepared.kept⟩

/-- Native `Layer.emit` on a prepared `UdpConfiguredStable` state writes `hd.len`
octets, appends `.pull (.base (.ordinary (.send ...)))` under the live effective
configuration, and preserves `UdpConfiguredStable` and `ReportSlotSound`. -/
theorem UdpConfiguredStable.emit {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (ready : Ready mem s n hd)
    (now : U64) (out : Slice U8) (length : out.length = hd.len.val)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ next encoded after events tagged',
      (UdpLayer mem).emit s now out = ok (next, encoded) ∧ encoded.length = hd.len.val ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ events)
        (h ++ [.down (.unit hd.requested encoded.val)]) after tagged' := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  obtain ⟨next, encoded, native⟩ :=
    emit_sim_from_rows mem rows st.body.sim ready rowView now out length fLive hSf
  obtain ⟨request, source, unit, udp, proof, consumed⟩ := native.after
  have reset : ∀ i sock, i.val < n.val → (uRowsEg mem).row s.rows i = ok (some sock) →
      g i.val = ⟨request, source, false⟩ :: (g i.val).drop 1 →
      (if request.destination.isV4 then sock.wait_v6 else .None) = .None := by
    intro i sock inside read gAt
    by_cases ipv4 : request.destination.isV4 = true
    · rw [ite_eq_left ipv4]
      rw [canonical i] at gAt
      cases queue : pendingAtRow i tagged with
      | nil => simp [queue] at gAt
      | cons packet _ =>
        rw [queue, List.map_cons] at gAt
        have sameReq : packet.request = request := congrArg Udp.Host.Taken.req (List.cons.inj gAt).1
        exact st.ipv4_marker inside read (by rw [queue]; rfl) (by rw [sameReq]; exact ipv4)
    · rw [ite_eq_right ipv4]
  obtain ⟨earlier, packet, later, position, key, finish⟩ :=
    st.consumed_send canonical consumed proof.sim reset
  have noDebt := st.slotSound (by rw [st.body.sim.errs, ready.1])
  have pending := noDebt packet (by rw [position]; simp)
  let sent : Udp.Host.Ev Msg :=
    .send (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap request) request source unit
  let tagged' := earlier ++ later
  let after : RunWithConfig :=
    { res := { udp := { udp with sending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken }
               pending := tagged'.map Prod.snd }
      live := q.live }
  have send : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary sent) after.res := by
    simpa only [after, tagged', List.map_append] using
      send_at_occurrence_cfg st.body.agrees position key pending proof.factual
        (Udp.Host.runStep_send_iff.mp proof.step)
  have run' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary sent))) after from ⟨rfl, send⟩)
  have kept' := kept_append_cfg_base_events (events := [.ordinary sent])
    (step := [.down (.unit hd.requested encoded.val)]) st.kept ⟨after, run'⟩ rfl rfl .nil
    (by
      change List.Forall₂ Udp.Host.udpResolutionReading.down [.unit hd.requested encoded.val]
        (sent.down ++ [])
      rw [List.append_nil]
      exact proof.down.imp fun x y r => (udpReading_down_iff x y).2 r)
  have hUps : ups (projectUdpHistory (h ++ [.down (.unit hd.requested encoded.val)])) =
      ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have slot' : after.res.ReportSlotSound :=
    st.slotSound.ordinary send (fun _ h => by dsimp only [sent] at h; cases h)
  exact ⟨next, encoded, after, [.pull (.base (.ordinary sent))], tagged', native.returns, proof.length,
    finish (l ++ [.pull (.base (.ordinary sent))]) _ (fun _ => by rw [hUps]) run' kept' slot'⟩

/-- Native `Layer.unsent` on a prepared `UdpConfiguredStable` state drops the
selected send, stores IP's refusal in the report slot (`send_error_at ≠ UNFIT`),
appends `.send` + `.takeError`, and preserves `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.unsent {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (ready : Ready mem s n hd)
    (now : U64) (reason : Nr) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ next after events tagged',
      (UdpLayer mem).unsent s now reason = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ events)
        (h ++ [.down (.request hd.requested), .unsent reason]) after tagged' := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have hSf : fLive.sendFacts = sendFactsOf c := effectiveConfigFacts_sendFacts q.live hSendFacts
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  obtain ⟨next, native⟩ :=
    unsent_sim_from_rows mem rows st.body.sim ready rowView now reason fLive hSf
  obtain ⟨request, source, unit, udp, proof, consumed⟩ := native.after
  obtain ⟨earlier, packet, later, position, key, finish⟩ :=
    st.consumed_send canonical consumed proof.sim (fun _ _ _ _ _ => rfl)
  have noDebt := st.slotSound (by rw [st.body.sim.errs, ready.1])
  have pending := noDebt packet (by rw [position]; simp)
  let sent : Udp.Host.Ev Msg :=
    .send (sendFactsOf c q.res.udp.host.ports q.res.udp.host.bootstrap request) request source unit
  let refused : Udp.Host.Ev Msg := .takeError (ipSendRefusalOf reason)
  let tagged' := earlier ++ later
  let newSending := (tagged'.map Prod.snd).map Udp.Host.PendingSend.taken
  let after : RunWithConfig :=
    { res := { udp := { udp with sending := newSending }, pending := tagged'.map Prod.snd }
      live := q.live }
  have steps := proof.steps
  change RunSteps fLive q.res.udp [sent, refused] udp at steps
  cases steps with
  | cons sendFact sendStep steps =>
    cases steps with
    | cons refusedFact refusedStep last =>
      cases last
      rename_i middle
      let mid : RunWithConfig :=
        { res := { after.res with udp := { middle with sending := newSending } }, live := q.live }
      have send : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary sent) mid.res := by
        simpa only [mid, after, tagged', newSending, List.map_append] using
          send_at_occurrence_cfg st.body.agrees position key pending sendFact
            (Udp.Host.runStep_send_iff.mp sendStep)
      have take := Udp.Host.runStep_takeError_iff.mp refusedStep
      have refuse : Udp.Host.ResolutionEvent.step fLive mid.res (.ordinary refused) after.res :=
        ⟨rfl, rfl, refusedFact, Udp.Host.runStep_takeError_iff.mpr { take with sending := rfl }, rfl⟩
      let evs : List UdpConfiguredEvent := [.pull (.base (.ordinary sent)), .pull (.base (.ordinary refused))]
      have run1 := Rfc.Runs.snoc st.run
        (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary sent))) mid from ⟨rfl, send⟩)
      have run2 := Rfc.Runs.snoc run1
        (show UdpConfiguredEvent.step facts₀ c₀ mid (.pull (.base (.ordinary refused))) after from ⟨rfl, refuse⟩)
      have run' : Rfc.Runs (udpConfiguredInit facts₀) (UdpConfiguredEvent.step facts₀ c₀) (l ++ evs) after := by
        simpa only [evs, List.append_assoc, List.singleton_append] using run2
      have kept' := kept_append_cfg_base_events (events := [.ordinary sent, .ordinary refused])
        (step := [.down (.request hd.requested), .unsent reason]) st.kept ⟨after, run'⟩
        (by
          have hb := proof.below
          change [sent, refused].flatMap Udp.Host.Ev.below = [belowOf (.never reason)] at hb
          have hMap : ([Udp.Host.ResolutionEvent.ordinary sent, .ordinary refused]).flatMap
              Udp.Host.ResolutionEvent.below = ([sent, refused].flatMap Udp.Host.Ev.below).map Sum.inl := by
            simp [Udp.Host.ResolutionEvent.below, List.map_append]
          rw [hMap, hb]
          change [Sum.inl (belowOf (.never reason))] =
            [Sum.inl (Udp.Host.udpReading.below (downs (h ++ [.down (.request hd.requested)])) (.never reason))]
          rw [udpReading_below_eq])
        (by
          have ha := proof.above
          change [sent, refused].flatMap Udp.Host.Ev.above = [] at ha
          change ([sent, refused].flatMap Udp.Host.Ev.above).map _ = []
          rw [ha]; rfl)
        (by
          have hu := proof.up
          change [sent, refused].flatMap Udp.Host.Ev.up = [] at hu
          change List.Forall₂ udpPullReading.up [] (([sent, refused].flatMap Udp.Host.Ev.up).map _)
          rw [hu]; exact .nil)
        (by
          change List.Forall₂ Udp.Host.udpResolutionReading.down [.request hd.requested]
            ([sent, refused].flatMap Udp.Host.Ev.down)
          exact proof.down.imp fun x y r => (udpReading_down_iff x y).2 r)
      have hUps : ups (projectUdpHistory (h ++ [.down (.request hd.requested), .unsent reason])) =
          ups (projectUdpHistory h) := by
        rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
      have slot' : after.res.ReportSlotSound :=
        (st.slotSound.ordinary send (fun _ h => by dsimp only [sent] at h; cases h)).ordinary
          refuse (fun _ h => by dsimp only [refused] at h; cases h)
      exact ⟨next, after, evs, tagged', native.returns,
        finish (l ++ evs) _ (fun _ => by rw [hUps]) run' kept' slot'⟩

/-- Native `Layer.deferred` marks the chosen socket deferred at `now` and
preserves `UdpConfiguredStable` with zero RFC events. -/
theorem UdpConfiguredStable.deferred {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (now : U64) :
    ∃ next, (UdpLayer mem).deferred s now = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l (h ++ [.deferred (callTime now)]) q tagged := by
  obtain ⟨next, run, sim, marks⟩ := deferred_sim mem rows st.body.sim now
  have kept' := st.kept.deferred (fun _ => rfl) (now := callTime now)
  have sameUp : ups (projectUdpHistory (h ++ [.deferred (callTime now)])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, show projectUdpHistory [.deferred (callTime now)] = [.deferred (callTime now)] from rfl,
      ups_deferred]
  have lifted : UdpConfiguredStable mem c₀ facts₀ n s l (h ++ [.deferred (callTime now)]) q tagged :=
    ⟨st.run, kept', st.notUnfit,
      ⟨by rw [sameUp]; exact st.body.sim, st.body.agrees, st.body.queueMap, st.body.heads,
        fun i sock hi hr => by rw [sameUp]; exact st.body.fifo i sock hi hr,
        st.body.tailsReady, st.body.tagPresent, st.body.emptyReady⟩, st.slotSound⟩
  have after : Sim mem (cfgWithLive c₀ q.live) next q.res.udp
      (ups (projectUdpHistory (h ++ [.deferred (callTime now)]))) n := by
    rw [sameUp]; exact sim
  by_cases active : ((s.chosen < n) && (now < core.num.U64.MAX)) = true
  · have activeFacts := active
    simp only [Bool.and_eq_true, decide_eq_true_eq] at activeFacts
    have earlier : now.val < U64.max := by
      have value : now.val < core.num.U64.MAX.val := activeFacts.2
      simpa [core.num.U64.MAX, U64.max_eq, U64.rMax] using value
    obtain ⟨_, others, selected⟩ := marks activeFacts.1 earlier
    refine ⟨next, run, lifted.with_deferral_flags rows after
      (fun i sock => if i = s.chosen then true else sock.deferred) ?_⟩
    intro i inside
    by_cases chosen : i = s.chosen
    · subst i
      obtain ⟨slot, write, access⟩ := rows.law.agree s.rows s.chosen
      rw [access.row, bind_ok]
      cases slot with
      | some sock => simpa only [Option.map_some, ↓reduceIte] using selected sock access.row
      | none =>
        have unchanged := rows.none_back s.rows s.chosen write access.row_mut
        unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen at run
        rw [st.body.sim.count, bind_ok, ite_eq_left active, access.row_mut, bind_ok,
          uncurry_apply_pair, unchanged] at run
        obtain ⟨actualRows, readRows, result⟩ := Library.bind_eq_ok.mp run
        obtain rfl := Library.ok_inj readRows
        obtain ⟨_, _, result⟩ := Library.bind_eq_ok.mp result
        split at result <;> obtain rfl := Library.ok_inj result <;> exact access.row
    · rw [others i chosen]
      obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
      rw [access.row, bind_ok]
      cases slot <;> simp [chosen]
  · refine ⟨next, run, lifted.with_deferral_flags rows after (fun _ sock => sock.deferred) ?_⟩
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred Udp.deferred_chosen at run
    rw [st.body.sim.count, bind_ok, ite_eq_right active] at run
    obtain rfl := (Library.ok_inj run).symm
    intro i _
    obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
    rw [show ({ s with chosen := core.num.Usize.MAX } : UdpState).rows = s.rows from rfl, access.row, bind_ok]
    cases slot <;> rfl

/-- Native `Layer.unblocked` clears deferrals and preserves `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.unblocked {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) :
    ∃ next, (UdpLayer mem).unblocked s = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  dsimp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal]
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, by simp [quiet], st⟩
  · obtain ⟨next, cleared⟩ := clear_deferred_spec mem rows st.body.sim
    refine ⟨next, by simp [quiet, cleared.clear], st.with_deferral_flags rows cleared.sim (fun _ _ => false) ?_⟩
    intro i inside
    obtain ⟨slot, _, access⟩ := rows.law.agree s.rows i
    rw [access.row, bind_ok]
    cases slot with
    | none => exact (cleared.rows i inside).1 access.row
    | some sock => exact (cleared.rows i inside).2 sock access.row

/-- Complete `MeetsRfc.prepare` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_prepare {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} (now : U64)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ o s' es, (UdpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) h ∧
      (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ Udp.maxLength ∧ True ∧
        OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
          ((udpConfiguredForm facts₀ c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
            OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
              ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
              ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', (UdpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
          UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es')
            (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∃ s'' es', (UdpTakes mem).LayerInst.deferred s' now = ok s'' ∧
          DeferredThen (udpConfiguredForm facts₀ c₀) udpPullReading
            (UdpConfiguredStableRel mem c₀ facts₀ n) s'' (l ++ es) es' h hd.requested now ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now))) ∧
      (o = none →
        OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now + 1)
          ((udpConfiguredForm facts₀ c₀).clock l now) ∧
        ((∃ s'', (UdpTakes mem).pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w →
            (udpConfiguredForm facts₀ c₀).clock l now < w.val →
            ¬ (udpConfiguredForm facts₀ c₀).Due (l ++ es) ((udpConfiguredForm facts₀ c₀).clock l now)) ∧
          ∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w → w.val = U64.max →
            (udpConfiguredForm facts₀ c₀).Recoverable (l ++ es) ((udpConfiguredForm facts₀ c₀).latest (l ++ es)) →
              QuietEnd false (UdpTakes mem) s' ((udpConfiguredForm facts₀ c₀).Finished (l ++ es)))) := by
  have rows := udpRowsOkOfLawful hRows
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨o, next, prepared, kept⟩ := st.prepare hM' rows now
  refine ⟨o, next, [], prepared.prepare, ⟨q, tagged, by simpa only [List.append_nil] using kept⟩,
    udpConfiguredForm_at facts₀ c₀ _ _, ?_, ?_⟩
  · intro hd selected
    obtain ⟨length, ready⟩ := prepared.ready hd selected
    refine ⟨length, trivial, (fun _ => by simpa only [List.append_nil] using st.recoverable rows hSendFacts _),
      ?_, ?_, ?_⟩
    · intro out capacity
      obtain ⟨s'', out', after, es', tagged', run, count, committed⟩ :=
        kept.emit rows ready now out capacity hSendFacts
      exact ⟨s'', out', es', run, count, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable rows hSendFacts _⟩
    · intro f
      obtain ⟨s'', after, es', tagged', run, committed⟩ := kept.unsent rows ready now f hSendFacts
      exact ⟨s'', es', run, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable rows hSendFacts _⟩
    · obtain ⟨s'', run, deferred⟩ := kept.deferred rows now
      have nextRel : UdpConfiguredStableRel mem c₀ facts₀ n s'' ((l ++ []) ++ []) (h ++ [.deferred (callTime now)]) :=
        ⟨q, tagged, by simpa only [List.append_nil] using deferred⟩
      exact ⟨s'', [], run, DeferredThen.plain (fun _ hp => hp) nextRel, udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using deferred.recoverable rows hSendFacts _⟩
  · intro nothing
    refine ⟨(fun _ => by simpa only [List.append_nil] using st.recoverable rows hSendFacts _), ?_⟩
    rintro ⟨s'', quiet⟩
    refine ⟨(fun _ _ _ due => due), ?_⟩
    intro w read maxWake _
    obtain ⟨_, errors, _⟩ := prepared.idle nothing s'' quiet
    obtain ⟨actual, wake⟩ := wake_sim mem rows kept.body.sim
    have readWake := Library.ok_inj (wake.call.symm.trans read)
    have top : w = core.num.U64.MAX := UScalar.eq_of_val_eq (by
      rw [maxWake]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
    have empty : q.res.pending = [] :=
      List.map_eq_nil_iff.mp (kept.body.agrees.trans (wake.idle.2 (readWake.trans top)))
    exact ⟨q, by simpa only [List.append_nil] using st.run, empty, errors⟩

/-- Complete `MeetsRfc.unblocked` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_unblocked {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ s', (UdpTakes mem).LayerInst.unblocked s = ok s' ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' l h := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨s', run, kept⟩ := st.unblocked (udpRowsOkOfLawful hRows)
  exact ⟨s', run, q, tagged, kept⟩

/-- Complete `MeetsRfc.wake` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_wake {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ w : U64, (UdpTakes mem).LayerInst.wake s = ok w ∧
      ((udpConfiguredForm facts₀ c₀).Recoverable l ((udpConfiguredForm facts₀ c₀).latest l) →
        ∀ t, ¬ (udpConfiguredForm facts₀ c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨_, _, st⟩ := rel
  obtain ⟨w, wake⟩ := wake_sim mem rows st.body.sim
  exact ⟨w, wake.call, fun _ t missing => (missing (st.recoverable rows hSendFacts t)).elim⟩

end ConfiguredEgress

#print axioms ipv4SendsReady_of_configured_run
#print axioms UdpConfiguredStable.prepare
#print axioms UdpConfiguredStable.emit
#print axioms UdpConfiguredStable.unsent
#print axioms UdpConfiguredStable.deferred
#print axioms UdpConfiguredStable.unblocked
#print axioms udpConfiguredStableRel_prepare
#print axioms udpConfiguredStableRel_unblocked
#print axioms udpConfiguredStableRel_wake

end StackGlue.Poll
