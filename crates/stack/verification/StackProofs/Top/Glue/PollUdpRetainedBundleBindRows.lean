import StackProofs.Top.Glue.PollUdpRetainedBundleCalls
import StackProofs.Top.Glue.PollUdpRetainedBundleSelect
import UdpLayer.Step.Bind

/-! `ToUdp.Bind` (both explicit port and ephemeral port selection) on
`RetainedUdpBundleState` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedBind

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

private abbrev uRowsBd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem find_free_row_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.find_free_row_loop mem r1 n at_ = Udp.find_free_row_loop mem r2 n at_ := by
  intro k; induction k with
  | zero => intro at_ hk hle; rw [Udp.find_free_row_loop, Udp.find_free_row_loop]; simp [show ¬ at_ < n by scalar_tac]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.find_free_row_loop, Udp.find_free_row_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none => simp only [acc1.row, (hSame.none_iff at_ hltv).mp acc1.row, bind_ok, hat1]; exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      have hRest := ih at1 (by omega) (by omega)
      simp only [acc1.row, h2, bind_ok, heq.port, hat1, hRest]

private theorem port_overlaps_loop_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k → at_.val ≤ n.val →
      Udp.port_overlaps_loop mem r1 req n at_ = Udp.port_overlaps_loop mem r2 req n at_ := by
  intro k; induction k with
  | zero =>
    intro at_ hk hle; have hge : ¬ at_ < n := by scalar_tac
    rw [Udp.port_overlaps_loop, Udp.port_overlaps_loop]; simp [hge]
  | succ k ih =>
    intro at_ hk hle
    have hlt : at_ < n := by scalar_tac
    have hltv : at_.val < n.val := by scalar_tac
    obtain ⟨at1, hat1, hat1v⟩ := usize_succ at_ n hltv
    rw [Udp.port_overlaps_loop, Udp.port_overlaps_loop]; simp only [hlt, ↓reduceIte]
    obtain ⟨o1, _, acc1⟩ := rows.law.agree r1 at_
    cases o1 with
    | none =>
      have h2 := (hSame.none_iff at_ hltv).mp acc1.row
      simp only [acc1.row, h2, bind_ok, hat1]; exact ih at1 (by omega) (by omega)
    | some s1 =>
      obtain ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hltv acc1.row
      simp only [acc1.row, h2, bind_ok, heq.port, heq.receive_port_eq]
      by_cases hp : (s2.port != 0#u16) = true
      · simp only [hp, ↓reduceIte]
        have sameRest := ih at1 (by omega) (by omega)
        simp only [hat1, bind_ok, sameRest]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte, hat1, bind_ok]; exact ih at1 (by omega) (by omega)

/-- Whether a request overlaps a bound port does not read the send queues. -/
theorem port_overlaps_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {s : UdpState} {r0 : Rows} (hSame : SameNonTxRows mem n s.rows r0)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    Udp.port_overlaps mem s req = Udp.port_overlaps mem { s with rows := r0 } req := by
  unfold Udp.port_overlaps
  rw [hSame.count1, hSame.count2, bind_ok, bind_ok]
  exact port_overlaps_loop_sameNonTx rows hSame req n.val 0#usize (by simp) (by scalar_tac)

theorem select_ephemeral_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n : Usize} {s : UdpState} {r0 : Rows}
    (hSame : SameNonTxRows mem n s.rows r0)
    (addr : Option fictionet_core.addresses.Address)
    (rem : Option (fictionet_core.addresses.Address × U16)) (rand : U32) :
    Udp.select_ephemeral mem s addr rem rand =
    Udp.select_ephemeral mem { s with rows := r0 } addr rem rand := by
  have loopEq : ∀ (k : Nat) (remCnt : U32) (port : U16), remCnt.val = k →
      Udp.select_ephemeral_loop mem s addr rem port remCnt =
      Udp.select_ephemeral_loop mem { s with rows := r0 } addr rem port remCnt := by
    intro k; induction k with
    | zero =>
      intro remCnt port hk
      have hng : ¬ remCnt > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]; simp [hng]
    | succ k ih =>
      intro remCnt port hk
      have hgt : remCnt > 0#u32 := by scalar_tac
      rw [Udp.select_ephemeral_loop, Udp.select_ephemeral_loop]; simp only [hgt, ↓reduceIte]
      have hOv := port_overlaps_sameNonTx rows hSame { address := addr, port := port, remote := rem }
      obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (U32.sub_spec (x := remCnt) (y := 1#u32) (by scalar_tac))
      simp only [hOv, hr1, bind_ok]
      congr 1; funext bOv; cases bOv with
      | false => rfl
      | true =>
        simp only [↓reduceIte]; congr 1; funext p1
        exact ih r1 p1 (by rw [hr1v.1, hk]; rfl)
  unfold Udp.select_ephemeral
  congr 1; funext off32; congr 1; funext startPort
  congr 1; funext port
  exact loopEq EPHEMERAL_COUNT.val EPHEMERAL_COUNT port rfl

theorem clash_iff_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n j : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (hj : j.val < n.val)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) :
    Clash (uRowsBd mem) r1 req j ↔ Clash (uRowsBd mem) r2 req j :=
  ⟨fun ⟨_, h1, hp1, hov⟩ => let ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hj h1
    ⟨s2, h2, by rw [← heq.port]; exact hp1, by rw [← heq.portOfSock_eq]; exact hov⟩,
   fun ⟨_, h2, hp2, hov⟩ => let ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hj h2
    ⟨s1, h1, by rw [heq.port]; exact hp2, by rw [heq.portOfSock_eq]; exact hov⟩⟩

theorem free_iff_sameNonTx {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {n j : Usize} {r1 r2 : Rows}
    (hSame : SameNonTxRows mem n r1 r2) (hj : j.val < n.val) :
    Free (uRowsBd mem) r1 j ↔ Free (uRowsBd mem) r2 j :=
  ⟨fun ⟨_, h1, hp1⟩ => let ⟨s2, h2, heq⟩ := hSame.row_some_of_left rows hj h1
    ⟨s2, h2, by rw [← heq.port]; exact hp1⟩,
   fun ⟨_, h2, hp2⟩ => let ⟨s1, h1, heq⟩ := hSame.row_some_of_right rows hj h2
    ⟨s1, h1, by rw [heq.port]; exact hp2⟩⟩

/-- The bind the queue-free table shows, as one event of the retained history. The answer may name
any row. -/
theorem RetainedUdpBundleState.bind_history {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s s0 next0 : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) (lf : LayerFactsOf c₀ facts₀)
    {req : fictionet_interface_datagrams_with_ports.BindRequest} {out : Slice U8}
    {answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    {g : Nat → List Udp.Host.Taken}
    (after : BindStep mem (cfgWithLive c₀ q.live) s0 { q.res.udp with sending := [] }
      (ups (projectUdpHistory h)) n g req out answer next0) :
    ∃ (ev : Udp.Host.Ev Msg) (udp' : Udp.Host.Run),
      let q' : RunWithConfig := { res := { q.res with udp := udp' }, live := q.live }
      let h' := h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]
      udp'.sending = q.res.udp.sending ∧
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [.configured (.pull (.base (.ordinary ev)))]) q' ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [.configured (.pull (.base (.ordinary ev)))]) h' ∧
      Sim mem (cfgWithLive c₀ q.live) next0 { udp' with sending := [] } (ups (projectUdpHistory h')) n ∧
      q'.res.ReportSlotSound ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) [.configured (.pull (.base (.ordinary ev)))] q' ∧
      ∀ e ∈ [RetainedUdpEvent.configured (.pull (.base (.ordinary ev)))], e.Plain := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨reply, host, result, _⟩ := after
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
  exact ⟨event, afterRes.udp, rfl, hRun', hKept', sim0', slot', RetainedUdpEvent.went_one ⟨rfl, hResStep⟩ trivial⟩

/-- Apply `Socket.check_source` on a newly bound socket carrying a `RetainedTxQueue`
at the same live configuration `c`. -/
theorem check_source_retained_sock {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    {c : Cfg} {s : UdpState} {ports boots : List Udp.Host.ReceivePort}
    {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (hCfg : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses)
    (hTx : RetainedTxQueue mem c ports boots sock.tx pending es met pay) :
    ∃ sock', Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s.source4 s.source6
        s.addresses = ok sock' ∧
      sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.rx = sock.rx ∧ sock'.deferred = sock.deferred ∧ sock'.bootstrap = sock.bootstrap ∧
      sock'.wait_v6 = sock.wait_v6 ∧ sock'.tx.len = sock.tx.len ∧
      (∀ sock2 sock2', sock2.address = sock.address →
        Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
          mem.AddressListInst sock2 s.source4 s.source6 s.addresses = ok sock2' →
        sock'.checked4 = sock2'.checked4 ∧ sock'.checked6 = sock2'.checked6) ∧
      ∃ es' met' pay', RetainedTxQueue mem c ports boots sock'.tx pending es' met' pay' := by
  rw [hCfg.source4, hCfg.source6]
  have checksAgree : ∀ a b a' b' : Socket U P, a.address = b.address →
      Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst a c.s4 c.s6 s.addresses = ok a' →
      Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst
        mem.AddressListInst b c.s4 c.s6 s.addresses = ok b' →
      a'.checked4 = b'.checked4 ∧ a'.checked6 = b'.checked6 := by
    intro a b a' b' hAddr first second
    unfold Socket.check_source at first second
    rw [← hAddr] at second
    cases hAddress : a.address with
    | none =>
      simp only [hAddress, UdpEffect.check_eq hCfg.addresses, bind_ok, uncurry_apply_pair] at first second
      obtain ⟨_, _, hFirst⟩ := Library.bind_ok_inv first
      obtain ⟨_, _, hSecond⟩ := Library.bind_ok_inv second
      obtain rfl := Library.ok_inj hFirst
      obtain rfl := Library.ok_inj hSecond
      exact ⟨rfl, rfl⟩
    | some addr =>
      cases addr <;>
        simp only [hAddress, UdpEffect.check_eq hCfg.addresses, bind_ok, uncurry_apply_pair] at first second <;>
        (obtain ⟨_, _, hFirst⟩ := Library.bind_ok_inv first
         obtain ⟨_, _, hSecond⟩ := Library.bind_ok_inv second
         obtain rfl := Library.ok_inj hFirst
         obtain rfl := Library.ok_inj hSecond
         exact ⟨rfl, rfl⟩)
  obtain ⟨sock', _, _, out⟩ := check_source_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst hM sock hTx.view c.s4 c.s6 s.addresses c.addrs
    hCfg.addresses
  have check := socketCheckSource_checked hM hCfg.addresses out.call
  obtain ⟨es', met', tx'⟩ := hTx.checked hCfg.cfg_ok rfl rfl check
  exact ⟨sock', out.call, check.same.port, check.same.address, check.same.remote, by rw [check.fields],
    by rw [check.fields], check.same.bootstrap, by rw [check.fields], by rw [check.fields],
    fun peer peer' same_ ran => checksAgree sock peer sock' peer' same_.symm out.call ran, es', met', pay, tx'⟩

/-- Lift `bind_sim`'s shadow result on `s0'` into `RetainedUdpNormalBody` when
binding into free row `F` (rechecking row `F`'s `tx` queue via `Socket.check_source`). -/
theorem bind_free_row_body {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsBd mem)) {c : Cfg} {s s0' : UdpState}
    {q : Udp.Host.RunWithResolution} {qUdp' : Udp.Host.Run} {ups ups' : List Up'}
    {n F : Usize} {sOrig sNew : Socket U P} {back1 : Option (Socket U P) → Rows}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (sim0' : Sim mem c s0' { qUdp' with sending := [] } ups' n)
    (hFn : F.val < n.val) (hOrig : (uRowsBd mem).row s.rows F = ok (some sOrig))
    (hrm1 : (uRowsBd mem).row_mut s.rows F = ok (some sOrig, back1))
    (hW6 : sNew.wait_v6 = sOrig.wait_v6) (hTxLen : sNew.tx.len = sOrig.tx.len)
    (hTxNew : ∃ es met pay, RetainedTxQueue mem c qUdp'.host.ports qUdp'.host.bootstrap
      sNew.tx (pendingAtRow F tagged) es met pay)
    (hSame' : SameNonTxRows mem n (back1 (some sNew)) s0'.rows)
    (hSendEq : qUdp'.sending = q.udp.sending)
    (eb' : U64) (hEb : eb' = s0'.ephemeral_binds)
    (hCfg : s.source4 = s0'.source4 ∧ s.source6 = s0'.source6 ∧
      s.size4_max = s0'.size4_max ∧ s.size6_max = s0'.size6_max ∧
      s.addresses = s0'.addresses ∧ s.send_error = s0'.send_error ∧
      s.send_error_at = s0'.send_error_at ∧ s.bootstrap = s0'.bootstrap ∧
      s.ephemeral_key = s0'.ephemeral_key) :
    RetainedUdpNormalBody mem c { s with rows := back1 (some sNew), ephemeral_binds := eb' }
      { q with udp := qUdp' } ups' n tagged := by
  have hwrit := rows.law.write s.rows F sOrig back1 hrm1 sNew
  have hSlots : Udp.Host.udpSlotCount (uRowsBd mem) (back1 (some sNew)) = c.slotCount :=
    (udpSlotCount_row_mut (uRowsBd mem) rows b.count hOrig hrm1).trans b.slots
  obtain ⟨g0, hg0, hgn0, _⟩ := sim0'.rows
  refine
    { config := ⟨hCfg.1.trans sim0'.config.source4, hCfg.2.1.trans sim0'.config.source6,
        hCfg.2.2.1.trans sim0'.config.size4_max, hCfg.2.2.2.1.trans sim0'.config.size6_max,
        hCfg.2.2.2.2.1.symm ▸ sim0'.config.addresses,
        sim0'.config.cfg_ok⟩
      bootstrapMode := by rw [hCfg.2.2.2.2.2.2.2.1]; exact sim0'.bootstrapMode
      ephemeral := ⟨hCfg.2.2.2.2.2.2.2.2.trans sim0'.ephemeral.1, by rw [hEb]; exact sim0'.ephemeral.2⟩
      count := hSame'.count1, slots := hSlots
      ports := fun p => by
        rw [sim0'.ports p]; constructor
        · rintro ⟨i, s2, hb, rfl⟩
          obtain ⟨s1, h1, heq⟩ := hSame'.row_some_of_right rows hb.lt hb.row
          exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound⟩, heq.portOfSock_eq.symm⟩
        · rintro ⟨i, s1, hb, rfl⟩
          obtain ⟨s2, h2, heq⟩ := hSame'.row_some_of_left rows hb.lt hb.row
          exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound⟩, heq.portOfSock_eq⟩
      nodup := sim0'.nodup
      apart := fun i j si sj hi hj hRi hRj hPi hPj hNe => by
        obtain ⟨si2, hRi2, heqi⟩ := hSame'.row_some_of_left rows hi hRi
        obtain ⟨sj2, hRj2, heqj⟩ := hSame'.row_some_of_left rows hj hRj
        rw [heqi.portOfSock_eq, heqj.portOfSock_eq]
        exact sim0'.apart i j si2 sj2 hi hj hRi2 hRj2 (by rw [← heqi.port]; exact hPi) (by rw [← heqj.port]; exact hPj) hNe
      heldPorts := sim0'.heldPorts
      errs := by rw [hCfg.2.2.2.2.2.1]; exact sim0'.errs
      sentBound := sim0'.sentBound
      perm := by rw [hSendEq]; exact b.perm
      far := sim0'.far
      boot := ⟨sim0'.boot.mode, fun p => by
          rw [sim0'.boot.ports p]; constructor
          · rintro ⟨i, s2, hb, rfl⟩
            obtain ⟨s1, h1, heq⟩ := hSame'.row_some_of_right rows hb.lt hb.row
            exact ⟨i, s1, ⟨hb.lt, h1, by rw [heq.port]; exact hb.bound, by rw [heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq.symm⟩
          · rintro ⟨i, s1, hb, rfl⟩
            obtain ⟨s2, h2, heq⟩ := hSame'.row_some_of_left rows hb.lt hb.row
            exact ⟨i, s2, ⟨hb.lt, h2, by rw [← heq.port]; exact hb.bound, by rw [← heq.bootstrap]; exact hb.acquiring, hb.boot⟩, heq.portOfSock_eq⟩,
        fun i s1 hi h1 hAcq => by
          obtain ⟨s2, h2, heq⟩ := hSame'.row_some_of_left rows hi h1
          have hb := sim0'.boot.acquiring i s2 hi h2 (by rw [← heq.bootstrap]; exact hAcq)
          exact ⟨by rw [heq.port]; exact hb.port_ne, by rw [heq.address]; exact hb.address, by rw [heq.remote]; exact hb.remote⟩⟩
      agrees := b.agrees.trans hSendEq.symm
      queueMap := b.queueMap
      heads := fun i sk hi hR hNe => by
        rw [hwrit.rows i] at hR
        by_cases hE : i = F
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          rw [hW6]; exact b.heads i sOrig hi hOrig (by rw [← hTxLen]; exact hNe)
        · rw [ite_eq_right hE] at hR; exact b.heads i sk hi hR hNe
      emptyRow := fun i hi hN => by
        have hN2 := (hSame'.none_iff i hi).mp hN
        rw [hwrit.rows i] at hN
        by_cases hE : i = F
        · subst hE; simp only [↓reduceIte, ok.injEq] at hN; cases hN
        · rw [ite_eq_right hE] at hN; exact ⟨(b.emptyRow i hi hN).1, (hgn0 i hi hN2).2⟩
      fifo := fun i sk hi hR => by
        obtain ⟨s2, h2, heq⟩ := hSame'.row_some_of_left rows hi hR
        have r0 := hg0 i s2 hi h2
        obtain ⟨esR, metR, payR, hRxR⟩ := r0.rx
        have hPo := heq.portOfSock_eq
        have hHeldEq : heldOfEntry sk payR.val = heldOfEntry s2 payR.val := by
          funext m; simp [heldOfEntry, hPo, heq.port]
        have hRx' : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst c qUdp'.host.held sk es met pay :=
          ⟨esR, metR, payR, ⟨by rw [heq.rx]; exact hRxR.view, hRxR.cap, hRxR.datagrams,
            fun e => hRxR.unbound (by rw [← heq.port]; exact e),
            fun e => by rw [hHeldEq, hPo]; exact hRxR.held (by rw [← heq.port]; exact e)⟩⟩
        rw [hwrit.rows i] at hR
        by_cases hE : i = F
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          exact ⟨by rw [r0.handle, heq.port, hPo], hRx', hTxNew⟩
        · rw [ite_eq_right hE] at hR
          obtain ⟨esT, metT, payT, hTxT⟩ := (b.fifo i sk hi hR).tx
          exact ⟨by rw [r0.handle, heq.port, hPo], hRx',
            ⟨esT, metT, payT, ⟨hTxT.view, hTxT.cap, hTxT.sends.imp fun _ _ hs => hs.with_ports_boots⟩⟩⟩
      tailsReady := b.tailsReady
      tagPresent := fun e he => by
        obtain ⟨hi, s0, h0⟩ := b.tagPresent e he
        refine ⟨hi, ?_⟩
        by_cases hE : e.1 = F
        · exact ⟨sNew, by rw [hwrit.rows e.1, ite_eq_left hE]⟩
        · exact ⟨s0, by rw [hwrit.rows e.1, ite_eq_right hE]; exact h0⟩
      emptyReady := fun i sk hi hR h0 => by
        rw [hwrit.rows i] at hR
        by_cases hE : i = F
        · subst hE; simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hR; subst sk
          rw [hW6]; exact b.emptyReady i sOrig hi hOrig (by rw [← hTxLen]; exact h0)
        · rw [ite_eq_right hE] at hR; exact b.emptyReady i sk hi hR h0 }

end RetainedBind

end StackGlue.Poll
