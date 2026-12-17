import StackProofs.Top.Glue.PollUdpRetainedBundleBindRows

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedBind

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsBd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `ToUdp.Bind` on `RetainedUdpBundleState` under live host addresses and
ephemeral port draw. -/
theorem RetainedUdpBundleState.bind {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsBd mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (lf : LayerFactsOf c₀ facts₀) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next q' es,
      Udp.call mem s now (.Bind req) out = ok (answer, next, out) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]) q' tagged ∧
      q'.live = q.live := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨r0, hSame0, sim0⟩ := st.body.toEmptyTxSim rows
  obtain ⟨g0, rowView0⟩ := sim0.rows
  obtain ⟨answer, next0, native⟩ :=
    bind_sim_from_rows mem hM rows st.body.config.cfg_ok sim0 now rowView0 req out
  obtain ⟨reply, host, result, _⟩ := native.after
  let selection := ephemeralDrawOf c.ephemeralKey q.res.udp.ephemeralBinds q.res.udp.host.ports (bindOf req)
  let command : Udp.Host.Event Msg :=
    .bind (hostAddressesOf c) ephemeralFacts selection (bindOf req) (some c.slotCount)
  let event : Udp.Host.Ev Msg := .step command (.bind reply)
  let afterRes : Udp.Host.RunWithResolution :=
    { q.res with udp := { q.res.udp with
        host
        ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.res.udp.ephemeralBinds command (.bind reply) } }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  let xs : List UdpPullHistoryItem :=
    [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]
  have factual : event.Factual fLive q.res.udp :=
    ⟨lfLive.host_addresses.symm, lfLive.ephemeral.symm, by rw [lfLive.ephemeral_draw], lfLive.max_ports.symm⟩
  have noEnd : ∀ p, command = .permitBootstrap p →
      (Udp.Host.Result.bind reply : Udp.Host.Result Msg) = .bootstrap .permitted → False :=
    fun _ impossible _ => by dsimp only [command] at impossible; cases impossible
  have udpStep : Udp.Host.RunStep q.res.udp event afterRes.udp := Udp.Host.runStep_step_iff.mpr
    ⟨(fun _ hc => by dsimp only [command] at hc; cases hc),
     (fun _ _ _ hc => by dsimp only [command] at hc; cases hc),
     result.step, (Udp.Host.sending_after_eq_self noEnd _).symm, rfl, rfl⟩
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary event) afterRes :=
    ⟨st.body.agrees, st.body.agrees, factual, udpStep, (Udp.Host.pending_after_eq_self noEnd _).symm⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary event)))) q' from ⟨rfl, hResStep⟩)
  have hKept' := kept_append_retained_base_events (events := [.ordinary event]) (step := xs) st.kept ⟨q', hRun'⟩
    rfl
    (by change [_] = [udpPullReading.above (ups h) (.call (.inl (.Bind req, out)))]; rw [udpPullReading_above_call_inl]; rfl)
    (.cons ((udpReading_up_iff (.answer (answer, out)) (.result (.bind reply))).2 result.answer) .nil) .nil
  have sim0' : Sim mem c next0 { afterRes.udp with sending := [] } (ups (projectUdpHistory (h ++ xs))) n := by
    rw [projectUdpHistory_append, ups_append]; exact result.sim
  have slot' : afterRes.ReportSlotSound :=
    st.slotSound.ordinary hResStep (fun _ hc => by dsimp only [event] at hc; cases hc)
  have hBind0 : ∃ fu, answer = some fu ∧ Udp.bind mem { s with rows := r0 } req = ok (fu, next0) := by
    have hc := native.returns; unfold Udp.call at hc
    obtain ⟨⟨fu, u1⟩, hbu, hok⟩ := Library.bind_ok_inv hc
    obtain ⟨rfl, rfl, _⟩ := Prod.mk.inj (Library.ok_inj hok)
    exact ⟨fu, rfl, hbu⟩
  obtain ⟨fu, hAnsEq, hB0⟩ := hBind0
  subst hAnsEq
  have finishSame : ∀ (eb' : U64), next0 = { s with rows := r0, ephemeral_binds := eb' } →
      Udp.bind mem s req = ok (fu, { s with ephemeral_binds := eb' }) →
      ∃ ans next q' es,
        Udp.call mem s now (.Bind req) out = ok (ans, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (ans, out)))]) q' tagged ∧
        q'.live = q.live := by
    intro eb' hN0 hBindS
    have hCallS : Udp.call mem s now (.Bind req) out = ok (some fu, { s with ephemeral_binds := eb' }, out) := by
      simp only [Udp.call, hBindS, bind_ok, uncurry_apply_pair]
    have body' := st.body.of_nonTxSim rows
      (s' := { s with ephemeral_binds := eb' }) (s0' := { s with rows := r0, ephemeral_binds := eb' })
      (qUdp' := afterRes.udp) (by rw [← hN0]; exact sim0') hSame0
      (SameSendQueues.refl rows s.rows) rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨some fu, { s with ephemeral_binds := eb' }, q', [.configured (.pull (.base (.ordinary event)))],
      hCallS, ⟨hRun', hKept', body'.config.send_error, body', slot'⟩, rfl⟩
  have finishBindRow : ∀ (F : Usize) (rq : fictionet_interface_datagrams_with_ports.BindRequest)
      (eb' : U64) (s1 s2 s1c s2c : Socket U P) (back1 back2 : Option (Socket U P) → Rows)
      (hFn : F.val < n.val)
      (h1 : (uRowsBd mem).row s.rows F = ok (some s1))
      (hrm1 : (uRowsBd mem).row_mut s.rows F = ok (some s1, back1))
      (h2 : (uRowsBd mem).row r0 F = ok (some s2))
      (hrm2 : (uRowsBd mem).row_mut r0 F = ok (some s2, back2))
      (hck1 : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
        { s1 with
          port := rq.port
          address := rq.address
          checked4 := .Unchecked
          checked6 := .Unchecked
          remote := rq.remote
          bootstrap := .Off } s.source4 s.source6 s.addresses = ok s1c)
      (hck2 : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
        { s2 with
          port := rq.port
          address := rq.address
          checked4 := .Unchecked
          checked6 := .Unchecked
          remote := rq.remote
          bootstrap := .Off } s.source4 s.source6 s.addresses = ok s2c)
      (hN0 : next0 = { s with rows := back2 (some s2c), ephemeral_binds := eb' })
      (hBindS : Udp.bind mem s req = ok (fu, { s with rows := back1 (some s1c), ephemeral_binds := eb' })),
      ∃ ans next q' es,
        Udp.call mem s now (.Bind req) out = ok (ans, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (ans, out)))]) q' tagged ∧
        q'.live = q.live := by
    intro F rq eb' s1 s2 s1c s2c back1 back2 hFn h1 hrm1 h2 hrm2 hck1 hck2 hN0 hBindS
    have hEq := hSame0.some_eq F s1 s2 hFn h1 h2
    obtain ⟨es1, met1, pay1, hTx1⟩ := (st.body.fifo F s1 hFn h1).tx
    let bound : Socket U P := { s1 with
      port := rq.port
      address := rq.address
      checked4 := .Unchecked
      checked6 := .Unchecked
      remote := rq.remote
      bootstrap := .Off }
    have retained : RetainedTxQueue mem c afterRes.udp.host.ports afterRes.udp.host.bootstrap
        bound.tx (pendingAtRow F tagged) es1 met1 pay1 :=
      ⟨hTx1.view, hTx1.cap, hTx1.sends.imp fun _ _ hs => hs.with_ports_boots⟩
    obtain ⟨s1c', hck1', hPo1, hAd1, hRe1, hRx1, hDf1, hBt1, hW61, hLen1, hChkEq, hTxNew1⟩ :=
      check_source_retained_sock hM st.body.config retained
    obtain rfl := Library.ok_inj (hck1.symm.trans hck1')
    let boundShadow : Socket U P := { s2 with
      port := rq.port
      address := rq.address
      checked4 := .Unchecked
      checked6 := .Unchecked
      remote := rq.remote
      bootstrap := .Off }
    obtain ⟨hC4, hC6⟩ := hChkEq boundShadow s2c rfl hck2
    obtain ⟨_, shadowRows, _, _⟩ := sim0.rows
    obtain ⟨es2, met2, pay2, hTx2⟩ := (shadowRows F s2 hFn h2).tx
    obtain ⟨s2c', hck2', hCs2⟩ := check_source_row _ _ _ _ hM
      { s2 with
        port := rq.port
        address := rq.address
        checked4 := .Unchecked
        checked6 := .Unchecked
        remote := rq.remote
        bootstrap := .Off }
      ⟨es2, met2, pay2, hTx2⟩ mem.AddressListInst s.addresses st.body.config.addresses
      s.source4 s.source6 st.body.config.source4 st.body.config.source6
    obtain rfl := Library.ok_inj (hck2.symm.trans hck2')
    have hw1 := rows.law.write s.rows F s1 back1 hrm1 s1c
    have hw2 := rows.law.write r0 F s2 back2 hrm2 s2c
    have hSame' : SameNonTxRows mem n (back1 (some s1c)) (back2 (some s2c)) :=
      ⟨hw1.count.trans hSame0.count1, hw2.count.trans hSame0.count2,
       fun j hj => by
         rw [hw1.rows j, hw2.rows j]; by_cases hE : j = F
         · subst hE; simp
         · rw [ite_eq_right hE, ite_eq_right hE]; exact hSame0.none_iff j hj,
       fun j sa sb hj ha hb => by
         rw [hw1.rows j] at ha; rw [hw2.rows j] at hb; by_cases hE : j = F
         · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at ha hb; subst sa; subst sb
           exact ⟨hPo1.trans hCs2.port.symm, hAd1.trans hCs2.address.symm, hRe1.trans hCs2.remote.symm,
             hRx1.trans (hEq.rx.trans hCs2.rx.symm), hDf1.trans (hEq.deferred.trans hCs2.deferred.symm),
             hBt1.trans hCs2.bootstrap.symm, hW61.trans (hEq.wait_v6.trans hCs2.wait_v6.symm), hC4, hC6⟩
         · rw [ite_eq_right hE] at ha; rw [ite_eq_right hE] at hb; exact hSame0.some_eq j sa sb hj ha hb⟩
    have body' := bind_free_row_body rows st.body
      (s0' := { s with rows := back2 (some s2c), ephemeral_binds := eb' })
      (qUdp' := afterRes.udp) (by rw [← hN0]; exact sim0')
      hFn h1 hrm1 hW61 hLen1 hTxNew1 hSame' rfl eb' rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hCallS : Udp.call mem s now (.Bind req) out =
        ok (some fu, { s with rows := back1 (some s1c), ephemeral_binds := eb' }, out) := by
      simp only [Udp.call, hBindS, bind_ok, uncurry_apply_pair]
    exact ⟨some fu, { s with rows := back1 (some s1c), ephemeral_binds := eb' }, q',
      [.configured (.pull (.base (.ordinary event)))], hCallS,
      ⟨hRun', hKept', body'.config.send_error, body', slot'⟩, rfl⟩
  -- Helper for `bind_ephemeral`
  have doEphemeral : Udp.bind mem s req = Udp.bind_ephemeral mem s req →
      Udp.bind mem { s with rows := r0 } req = Udp.bind_ephemeral mem { s with rows := r0 } req →
      ∃ ans next q' es,
        Udp.call mem s now (.Bind req) out = ok (ans, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (ans, out)))]) q' tagged ∧
        q'.live = q.live := by
    intro hBE1 hBE0
    rw [hBE0] at hB0
    have hFfrEq : Udp.find_free_row mem s = Udp.find_free_row mem { s with rows := r0 } := by
      unfold Udp.find_free_row; rw [hSame0.count1, hSame0.count2, bind_ok, bind_ok]
      exact find_free_row_loop_sameNonTx rows hSame0 n.val 0#usize (by simp) (by scalar_tac)
    unfold Udp.bind_ephemeral at hB0
    obtain ⟨fo, hfo, h1⟩ := Library.bind_ok_inv hB0
    cases fo with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h1)
      exact finishSame s.ephemeral_binds rfl (by rw [hBE1]; unfold Udp.bind_ephemeral; simp [hFfrEq, hfo])
    | some F =>
      obtain ⟨rand, hrand, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨eb1, heb1, h3⟩ := Library.bind_ok_inv h2
      have hSelEq : Udp.select_ephemeral mem { s with ephemeral_binds := eb1 } req.address req.remote rand =
          Udp.select_ephemeral mem { s with rows := r0, ephemeral_binds := eb1 } req.address req.remote rand :=
        select_ephemeral_sameNonTx rows (s := { s with ephemeral_binds := eb1 }) hSame0 req.address req.remote rand
      obtain ⟨po, hpo, h4⟩ := Library.bind_ok_inv h3
      cases po with
      | none =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
        exact finishSame eb1 rfl (by rw [hBE1]; unfold Udp.bind_ephemeral; simp [hFfrEq, hfo, hrand, heb1, hSelEq, hpo])
      | some port =>
        obtain ⟨⟨o2, back2⟩, hrm2, h5⟩ := Library.bind_ok_inv h4
        obtain ⟨o2', back2', acc2⟩ := rows.law.agree r0 F
        obtain ⟨hOption, hBack⟩ := Prod.mk.inj (Library.ok_inj (acc2.row_mut.symm.trans hrm2))
        subst o2' back2'
        cases o2 with
        | none =>
          have hN1 := (sameNonTx_none_any rows hSame0 F).mpr acc2.row
          obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows F
          rw [acc1.row] at hN1; obtain rfl := Library.ok_inj hN1
          have hB2 := rows.none_back r0 F back2 acc2.row_mut
          have hB1 := rows.none_back s.rows F back1 acc1.row_mut
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h5)
          exact finishSame eb1 (by rw [hB2]) (by
            rw [hBE1]; unfold Udp.bind_ephemeral
            simp [hFfrEq, hfo, hrand, heb1, hSelEq, hpo, acc1.row_mut, hB1])
        | some s2 =>
          obtain ⟨hFn, s1, h1', hEq⟩ := sameNonTx_some_any_right rows hSame0 acc2.row
          obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows F
          have hOption := Library.ok_inj (acc1.row.symm.trans h1')
          subst o1
          obtain ⟨⟨bo, s2b⟩, hsb2, h6⟩ := Library.bind_ok_inv h5
          obtain ⟨s2c, hck2, h7⟩ := Library.bind_ok_inv h6
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h7)
          have hR0 : ∀ i, ∃ o, (uRowsBd mem).row r0 i = ok o := fun i => by
            obtain ⟨o, _, acc⟩ := rows.law.agree r0 i; exact ⟨o, acc.row⟩
          have ebEq : eb1 = core.num.U64.wrapping_add s.ephemeral_binds 1#u64 := (Library.ok_inj heb1).symm
          obtain ⟨shadowQueue, shadowRows, shadowRead, shadowOrder⟩ := sim0.rows
          have hEbVal : eb1.val = (q.res.udp.ephemeralBinds + 1) % 2 ^ 64 := by
            rw [ebEq, core.num.U64.wrapping_add_val_eq]
            have hSize : UScalar.size UScalarTy.U64 = 2 ^ 64 := by scalar_tac
            rw [hSize]
            change (s.ephemeral_binds.val + 1) % (2 ^ 64) =
              (q.res.udp.ephemeralBinds + 1) % (2 ^ 64)
            rw [sim0.ephemeral.2, Nat.mod_add_mod]
          have simEphemeral : Sim mem c { s with rows := r0, ephemeral_binds := eb1 }
              { q.res.udp with sending := [], ephemeralBinds := q.res.udp.ephemeralBinds + 1 }
              (ups (projectUdpHistory h)) n :=
            { sim0 with ephemeral := ⟨sim0.ephemeral.1, hEbVal⟩
                        rows := ⟨shadowQueue,
                          fun i sk hi read =>
                            let row := shadowRows i sk hi read
                            ⟨row.handle, row.rx, row.tx⟩,
                          shadowRead, shadowOrder⟩ }
          obtain ⟨po', hpo', _, hPortOk⟩ := select_ephemeral_spec mem simEphemeral hR0 req rand
          have hpoEq : po' = some port := Library.ok_inj (hpo'.symm.trans hpo)
          have hpne0 : port ≠ 0#u16 := (hPortOk port hpoEq).2.1
          have hsb2' := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 { req with port := port } hpne0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hsb2.symm.trans hsb2'))
          have hsb1 := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 { req with port := port } hpne0
          obtain ⟨es1, met1, pay1, hTx1⟩ := (st.body.fifo F s1 hFn acc1.row).tx
          obtain ⟨s1c, hck1, _⟩ := check_source_retained_sock hM st.body.config
            (sock := { s1 with
              port := port
              address := req.address
              checked4 := .Unchecked
              checked6 := .Unchecked
              remote := req.remote
              bootstrap := .Off }) hTx1
          exact finishBindRow F { req with port := port } eb1 s1 s2 s1c s2c back1 back2 hFn
            acc1.row acc1.row_mut acc2.row acc2.row_mut hck1 hck2 rfl
            (by rw [hBE1]; unfold Udp.bind_ephemeral; simp [hFfrEq, hfo, hrand, heb1, hSelEq, hpo, acc1.row_mut, hsb1, hck1])
  -- Helper for `bind_loop0..3`
  let BindLoopStep (rowsTbl : Rows)
      (loop : Usize → Usize → Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × Rows)) : Prop :=
    ∀ free at', loop free at' = do
      if at' < n then
        let o ← (uRowsBd mem).row rowsTbl at'
        match o with
        | none =>
          let at1 ← at' + 1#usize
          loop free at1
        | some sk =>
          if sk.port = 0#u16 then
            let free1 ← if free = core.num.Usize.MAX then ok at' else ok free
            let at1 ← at' + 1#usize
            loop free1 at1
          else
            let rp ← Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
              mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk
            let b ← overlaps rp req
            if b then
              ok (.Refused .InUse, none, rowsTbl)
            else
              let at1 ← at' + 1#usize
              loop free at1
      else
        let (o, back) ← (uRowsBd mem).row_mut rowsTbl free
        match o with
        | none => ok (.Refused .TableFull, none, back none)
        | some sk =>
          let (bo, sk1) ← Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sk req
          let sk2 ← Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst
            sk1 s.source4 s.source6 s.addresses
          ok (bo, some free, back (some sk2))
  have doBindLoop : ∀ (hrq : req.port ≠ 0#u16)
      (loop1 loop0 : Usize → Usize → Result (fictionet_interface_datagrams_with_ports.BindOutcome × Option Usize × Rows)),
      BindLoopStep s.rows loop1 → BindLoopStep r0 loop0 →
      (Udp.bind mem s req = do let (bo, o, t) ← loop1 core.num.Usize.MAX 0#usize; ok (.Bound bo o, { s with rows := t })) →
      (Udp.bind mem { s with rows := r0 } req = do let (bo, o, t) ← loop0 core.num.Usize.MAX 0#usize; ok (.Bound bo o, { s with rows := t })) →
      ∃ ans next q' es,
        Udp.call mem s now (.Bind req) out = ok (ans, next, out) ∧
        RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (ans, out)))]) q' tagged ∧
        q'.live = q.live := by
    intro hrq loop1 loop0 hunf1 hunf0 hB1Eq hB0Eq
    have hchk1 : ∀ F s1, F.val < n.val → (uRowsBd mem).row s.rows F = ok (some s1) → s1.port = 0#u16 →
        ∀ o sb, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s1 req = ok (o, sb) →
        ∃ sc, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sb s.source4 s.source6 s.addresses = ok sc := by
      intro F s1 hF hs1 _ o sb hsb
      rw [socket_bind_bound _ _ _ _ s1 req hrq] at hsb
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hsb)
      obtain ⟨es1, met1, pay1, hTx1⟩ := (st.body.fifo F s1 hF hs1).tx
      let bound : Socket U P := { s1 with
        port := req.port
        address := req.address
        checked4 := .Unchecked
        checked6 := .Unchecked
        remote := req.remote
        bootstrap := .Off }
      obtain ⟨sc, hck, _⟩ := check_source_retained_sock hM st.body.config (sock := bound) hTx1
      exact ⟨sc, hck⟩
    have hchk0 : ∀ F s2, F.val < n.val → (uRowsBd mem).row r0 F = ok (some s2) → s2.port = 0#u16 →
        ∀ o sb, Socket.bind mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s2 req = ok (o, sb) →
        ∃ sc, Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sb s.source4 s.source6 s.addresses = ok sc := by
      intro F s2 hF hs2 _ o sb hsb
      rw [socket_bind_bound _ _ _ _ s2 req hrq] at hsb
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj hsb)
      obtain ⟨es2, met2, pay2, hTx2⟩ := (sim0.rows.choose_spec.1 F s2 hF hs2).tx
      let bound : Socket U P := { s2 with
        port := req.port
        address := req.address
        checked4 := .Unchecked
        checked6 := .Unchecked
        remote := req.remote
        bootstrap := .Off }
      obtain ⟨sc, hck, _⟩ := check_source_row _ _ _ _ hM bound ⟨es2, met2, pay2, hTx2⟩
        mem.AddressListInst s.addresses st.body.config.addresses s.source4 s.source6
        st.body.config.source4 st.body.config.source6
      exact ⟨sc, hck⟩
    obtain ⟨r1, hres1⟩ := bind_loop_generic _ _ _ _ _ rows s.rows req n st.body.count _ loop1 hunf1 hchk1
      n.val 0#usize core.num.Usize.MAX (by simp) (by simp) (.none rfl (fun _ hj => by simp at hj))
    obtain ⟨r0o, hres0⟩ := bind_loop_generic _ _ _ _ _ rows r0 req n hSame0.count2 _ loop0 hunf0 hchk0
      n.val 0#usize core.num.Usize.MAX (by simp) (by simp) (.none rfl (fun _ hj => by simp at hj))
    rw [hB0Eq, hres0.returns, bind_ok] at hB0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hB0)
    cases hres0.after with
    | clash j0 hc0 =>
      have hRefused := hc0.refused
      subst r0o
      cases hres1.after with
      | clash j1 hc1 =>
        have hReturned := hres1.returns
        rw [hc1.refused] at hReturned
        exact finishSame s.ephemeral_binds rfl (by rw [hB1Eq, hReturned, bind_ok, uncurry_apply_pair]; rfl)
      | full hnc1 _ _ => exact absurd ((clash_iff_sameNonTx rows hSame0 hc0.below req).mpr hc0.clash) (hnc1 j0 (Nat.zero_le _) hc0.below)
      | binds hnc1 _ _ _ => exact absurd ((clash_iff_sameNonTx rows hSame0 hc0.below req).mpr hc0.clash) (hnc1 j0 (Nat.zero_le _) hc0.below)
    | full hnc0 hnf0 href0 =>
      subst r0o
      cases hres1.after with
      | clash j1 hc1 => exact absurd ((clash_iff_sameNonTx rows hSame0 hc1.below req).mp hc1.clash) (hnc0 j1 (Nat.zero_le _) hc1.below)
      | full _ _ href1 =>
        have hReturned := hres1.returns
        rw [href1] at hReturned
        exact finishSame s.ephemeral_binds rfl (by rw [hB1Eq, hReturned, bind_ok, uncurry_apply_pair]; rfl)
      | binds _ F1 _ hb1 => exact absurd ((free_iff_sameNonTx rows hSame0 hb1.below).mp hb1.free) (hnf0 F1 hb1.below)
    | binds hnc0 F0 w0 hb0 =>
      cases hres1.after with
      | clash j1 hc1 => exact absurd ((clash_iff_sameNonTx rows hSame0 hc1.below req).mp hc1.clash) (hnc0 j1 (Nat.zero_le _) hc1.below)
      | full _ hnf1 _ => exact absurd ((free_iff_sameNonTx rows hSame0 hb0.below).mpr hb0.free) (hnf1 F0 hb0.below)
      | binds _ F1 w1 hb1 =>
        have hFEq : F1 = F0 := by
          apply UScalar.eq_of_val_eq
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hb0.first F1 hlt ((free_iff_sameNonTx rows hSame0 hb1.below).mp hb1.free)
          · exact hb1.first F0 hgt ((free_iff_sameNonTx rows hSame0 hb0.below).mpr hb0.free)
        subst hFEq
        have hsb0 := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst w0.sock req hrq
        obtain ⟨hbo0, hbd0⟩ := Prod.mk.inj (Library.ok_inj (hb0.bind.symm.trans hsb0))
        have hsb1 := socket_bind_bound mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst w1.sock req hrq
        obtain ⟨hbo1, hbd1⟩ := Prod.mk.inj (Library.ok_inj (hb1.bind.symm.trans hsb1))
        obtain ⟨o1, back1, acc1⟩ := rows.law.agree s.rows F1
        obtain ⟨hEqS1, hEqB1⟩ := Prod.mk.inj (Library.ok_inj (acc1.row_mut.symm.trans hb1.row))
        subst o1; subst back1
        obtain ⟨o2, back2, acc2⟩ := rows.law.agree r0 F1
        obtain ⟨hEqS2, hEqB2⟩ := Prod.mk.inj (Library.ok_inj (acc2.row_mut.symm.trans hb0.row))
        subst o2; subst back2
        have hReturned := hres1.returns
        rw [hb1.result] at hReturned
        have hck1' := hb1.check; rw [hbd1] at hck1'
        have hck0' := hb0.check; rw [hbd0] at hck0'
        exact finishBindRow F1 req s.ephemeral_binds w1.sock w0.sock w1.checked w0.checked w1.back w0.back
          hb1.below acc1.row hb1.row acc2.row hb0.row hck1' hck0' (by rw [hb0.result])
          (by rw [hB1Eq, hReturned, bind_ok, hb0.result, uncurry_apply_pair]; simp only [hbo1, hbo0]; rfl)
  -- Dispatch on `req` cases (matching `Udp.bind`)
  rcases req with ⟨addr, port, rem⟩
  cases rem with
  | none =>
    cases addr with
    | none =>
      by_cases h0 : port = 0#u16
      · exact doEphemeral (by unfold Udp.bind; simp [h0]) (by unfold Udp.bind; simp [h0])
      · exact doBindLoop h0
          (fun f a => Udp.bind_loop0 mem s.rows s.source4 s.source6 s.addresses port n f a)
          (fun f a => Udp.bind_loop0 mem r0 s.source4 s.source6 s.addresses port n f a)
          (fun f a => by dsimp only; rw [Udp.bind_loop0]; rfl) (fun f a => by dsimp only; rw [Udp.bind_loop0]; rfl)
          (by unfold Udp.bind; simp [h0, st.body.count]) (by unfold Udp.bind; simp [h0, hSame0.count2])
    | some a =>
      have hOwnEq : Udp.own mem s a = Udp.own mem { s with rows := r0 } a := rfl
      obtain ⟨bown, hown, _⟩ := own_spec mem st.body.config.cfg_ok st.body.config.source4 st.body.config.source6 st.body.config.addresses a
      have hown0 : Udp.own mem { s with rows := r0 } a = ok bown := hOwnEq.symm.trans hown
      cases bown with
      | false =>
        unfold Udp.bind at hB0; simp only [hown0, bind_ok, Bool.false_eq_true, ↓reduceIte] at hB0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hB0)
        exact finishSame s.ephemeral_binds rfl (by unfold Udp.bind; simp [hown])
      | true =>
        by_cases h0 : port = 0#u16
        · exact doEphemeral (by unfold Udp.bind; simp [hown, h0]) (by unfold Udp.bind; simp [hown0, h0])
        · exact doBindLoop h0
            (fun f at' => Udp.bind_loop1 mem s.rows s.source4 s.source6 s.addresses a port n f at')
            (fun f at' => Udp.bind_loop1 mem r0 s.source4 s.source6 s.addresses a port n f at')
            (fun f at' => by dsimp only; rw [Udp.bind_loop1]; rfl) (fun f at' => by dsimp only; rw [Udp.bind_loop1]; rfl)
            (by unfold Udp.bind; simp [hown, h0, st.body.count]) (by unfold Udp.bind; simp [hown0, h0, hSame0.count2])
  | some p =>
    rcases p with ⟨ra, rp⟩
    by_cases hrp0 : rp = 0#u16
    · subst hrp0; unfold Udp.bind at hB0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hB0)
      exact finishSame s.ephemeral_binds rfl (by unfold Udp.bind; rfl)
    · cases addr with
      | none =>
        by_cases h0 : port = 0#u16
        · exact doEphemeral
            (by rw [udp_bind_some_ne_zero _ s none port ra rp hrp0]; simp [h0])
            (by rw [udp_bind_some_ne_zero _ { s with rows := r0 } none port ra rp hrp0]; simp [h0])
        · exact doBindLoop h0
            (fun f at' => Udp.bind_loop2 mem s.rows s.source4 s.source6 s.addresses port ra rp n f at')
            (fun f at' => Udp.bind_loop2 mem r0 s.source4 s.source6 s.addresses port ra rp n f at')
            (fun f at' => by dsimp only; rw [Udp.bind_loop2]; rfl) (fun f at' => by dsimp only; rw [Udp.bind_loop2]; rfl)
            (by rw [udp_bind_some_ne_zero _ s none port ra rp hrp0]; simp [h0, st.body.count])
            (by rw [udp_bind_some_ne_zero _ { s with rows := r0 } none port ra rp hrp0]; simp [h0, hSame0.count2])
      | some a =>
        have hOwnEq : Udp.own mem s a = Udp.own mem { s with rows := r0 } a := rfl
        obtain ⟨bown, hown, _⟩ := own_spec mem st.body.config.cfg_ok st.body.config.source4 st.body.config.source6 st.body.config.addresses a
        have hown0 : Udp.own mem { s with rows := r0 } a = ok bown := hOwnEq.symm.trans hown
        cases bown with
        | false =>
          rw [udp_bind_some_ne_zero _ { s with rows := r0 } (some a) port ra rp hrp0] at hB0
          simp only [hown0, bind_ok, Bool.false_eq_true, ↓reduceIte] at hB0
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hB0)
          exact finishSame s.ephemeral_binds rfl (by
            rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]; simp [hown])
        | true =>
          obtain ⟨bsf, hsf⟩ : ∃ bsf, same_family a ra = ok bsf := by
            cases a <;> cases ra <;> exact ⟨_, rfl⟩
          cases bsf with
            | false =>
              rw [udp_bind_some_ne_zero _ { s with rows := r0 } (some a) port ra rp hrp0] at hB0
              simp only [hown0, hsf, bind_ok, Bool.false_eq_true, ↓reduceIte] at hB0
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hB0)
              exact finishSame s.ephemeral_binds rfl (by
                rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]; simp [hown, hsf])
            | true =>
              by_cases h0 : port = 0#u16
              · exact doEphemeral
                  (by rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]; simp [hown, hsf, h0])
                  (by rw [udp_bind_some_ne_zero _ { s with rows := r0 } (some a) port ra rp hrp0]; simp [hown0, hsf, h0])
              · exact doBindLoop h0
                  (fun f at' => Udp.bind_loop3 mem s.rows s.source4 s.source6 s.addresses a port ra rp n f at')
                  (fun f at' => Udp.bind_loop3 mem r0 s.source4 s.source6 s.addresses a port ra rp n f at')
                  (fun f at' => by dsimp only; rw [Udp.bind_loop3]; rfl) (fun f at' => by dsimp only; rw [Udp.bind_loop3]; rfl)
                  (by rw [udp_bind_some_ne_zero _ s (some a) port ra rp hrp0]; simp [hown, hsf, h0, st.body.count])
                  (by rw [udp_bind_some_ne_zero _ { s with rows := r0 } (some a) port ra rp hrp0]; simp [hown0, hsf, h0, hSame0.count2])

end RetainedBind

#print axioms RetainedUdpBundleState.bind

end StackGlue.Poll
