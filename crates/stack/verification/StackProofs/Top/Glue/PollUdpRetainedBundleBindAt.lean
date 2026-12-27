import StackProofs.Top.Glue.PollPublicUdpCheckedBindShadow
import UdpLayer.Step.BindAt
import UdpLayer.Top.SocketBind

/-! # `Udp::bind_at` on the retained state

A bind on a row the caller names answers whatever is queued there, and keeps the retained state. The
bind over the table without its send queues gives the answer; the queue of the row is checked against
the sources and stays. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams_with_ports (BindRequest BindOutcome)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBa (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The write of a bound row answers over the real table too: the source check of its queue does. -/
private theorem bind_row_returns {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsBa mem)) {c : Cfg} {s : UdpState} {ports boots : List Udp.Host.ReceivePort}
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses)
    {slot : Usize} {sock : Socket U P} (read : (uRowsBa mem).row s.rows slot = ok (some sock))
    {pending : List Udp.Host.PendingSend}
    (queue : ∃ es met pay, RetainedTxQueue mem c ports boots sock.tx pending es met pay)
    {shadow : Rows} (found : ∃ sock₀, (uRowsBa mem).row shadow slot = ok (some sock₀))
    {req : BindRequest} {outcome : BindOutcome} {s₀' : UdpState}
    (ran₀ : BindRowRun mem { s with rows := shadow } slot req outcome s₀') :
    ∃ s', BindRowRun mem s slot req outcome s' := by
  obtain ⟨o, back, access⟩ := rows.law.agree s.rows slot
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨es, met, pay, tx⟩ := queue
  cases ran₀ with
  | missing write₀ =>
    obtain ⟨_, _, access₀⟩ := rows.law.agree shadow slot
    obtain ⟨sock₀, found⟩ := found
    rw [(Prod.mk.inj (Library.ok_inj (access₀.row_mut.symm.trans write₀))).1] at access₀
    exact nomatch Library.ok_inj (access₀.row.symm.trans found)
  | wrote _ bind₀ _ =>
    obtain ⟨bound, bind, sameTx, _⟩ := socket_bind_any _ _ _ _ sock bind₀
    obtain ⟨checked, check, _⟩ := check_source_retained_sock hM config (sock := bound) (sameTx ▸ tx)
    exact ⟨_, .wrote access.row_mut bind check⟩

/-- `bind_at` answers over the real table as it does over the one without send queues. -/
private theorem bind_at_returns {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsBa mem)) {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (body : RetainedUdpNormalBody mem c s q ups n tagged) {shadow : Rows}
    (alike : SameNonTxRows mem n s.rows shadow) {slot : Usize} (free : Free (uRowsBa mem) s.rows slot)
    {req : BindRequest} {outcome : BindOutcome} {s₀' : UdpState}
    (ran₀ : Udp.bind_at mem { s with rows := shadow } slot req = ok (outcome, s₀')) :
    ∃ s', Udp.bind_at mem s slot req = ok (outcome, s') := by
  obtain ⟨sock, read, unbound⟩ := free
  have inside : slot.val < n.val := by
    by_contra out
    exact nomatch Library.ok_inj (read.symm.trans (rows.past _ _ slot alike.count1 (by omega)))
  obtain ⟨sock₀, read₀, socks⟩ := alike.row_some_of_left rows inside read
  have queue := (body.fifo slot sock inside read).tx
  have overlaps := port_overlaps_sameNonTx rows alike req
  have unbound₀ : ∀ {found : Socket U P}, (uRowsBa mem).row shadow slot = ok (some found) →
      found.port = 0#u16 := by
    intro found at_
    obtain rfl := Option.some.inj (Library.ok_inj (read₀.symm.trans at_))
    exact socks.port ▸ unbound
  cases (bind_at_effect mem _ _ _ _ _).mp ran₀ with
  | invalid refused => exact ⟨_, (bind_at_effect mem _ _ _ _ _).mpr (.invalid refused)⟩
  | missing _ absent => exact nomatch Library.ok_inj (absent.symm.trans read₀)
  | occupied _ found bound => exact (bound (unbound₀ found)).elim
  | noPort valid _ _ zero draw select =>
    exact ⟨_, (bind_at_effect mem _ _ _ _ _).mpr (.noPort valid read unbound zero draw
      ((select_ephemeral_sameNonTx rows (s := drewPort s) alike req.address req.remote _).trans select))⟩
  | drawn valid _ _ zero draw select write =>
    obtain ⟨s', wrote⟩ := bind_row_returns hM rows (s := drewPort s) body.config read queue ⟨_, read₀⟩ write
    exact ⟨s', (bind_at_effect mem _ _ _ _ _).mpr (.drawn valid read unbound zero draw
      ((select_ephemeral_sameNonTx rows (s := drewPort s) alike req.address req.remote _).trans select) wrote)⟩
  | inUse valid _ _ named overlap =>
    exact ⟨_, (bind_at_effect mem _ _ _ _ _).mpr (.inUse valid read unbound named (overlaps.trans overlap))⟩
  | named valid _ _ named apart write =>
    obtain ⟨s', wrote⟩ := bind_row_returns hM rows body.config read queue ⟨_, read₀⟩ write
    exact ⟨s', (bind_at_effect mem _ _ _ _ _).mpr
      (.named valid read unbound named (overlaps.trans apart) wrote)⟩

/-- What the write of a bound row leaves of its queue. -/
private theorem bind_row_queue {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsBa mem)) {c : Cfg} {s s' : UdpState} {ports boots : List Udp.Host.ReceivePort}
    (config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses)
    {slot : Usize} {sock : Socket U P} (read : (uRowsBa mem).row s.rows slot = ok (some sock))
    {pending : List Udp.Host.PendingSend}
    (queue : ∃ es met pay, RetainedTxQueue mem c ports boots sock.tx pending es met pay)
    {req : BindRequest} {outcome : BindOutcome} (ran : BindRowRun mem s slot req outcome s') :
    ∃ back new, (uRowsBa mem).row_mut s.rows slot = ok (some sock, back) ∧ s'.rows = back (some new) ∧
      new.wait_v6 = sock.wait_v6 ∧ new.tx.len = sock.tx.len ∧
      ∃ es met pay, RetainedTxQueue mem c ports boots new.tx pending es met pay := by
  obtain ⟨o, back, access⟩ := rows.law.agree s.rows slot
  obtain rfl := Library.ok_inj (access.row.symm.trans read)
  obtain ⟨es, met, pay, tx⟩ := queue
  cases ran with
  | missing write => exact nomatch (Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans write))).1
  | @wrote _ sock' bound checked _ write bind check =>
    obtain ⟨some_, rfl⟩ := Prod.mk.inj (Library.ok_inj (access.row_mut.symm.trans write))
    obtain rfl := Option.some.inj some_
    have shape : bound.tx = sock.tx ∧ bound.wait_v6 = sock.wait_v6 := by
      obtain ⟨_, again, kept⟩ := socket_bind_any _ _ _ _ sock bind
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj (bind.symm.trans again))
      exact kept
    obtain ⟨_, check', _, _, _, _, _, _, wait, length, _, queue'⟩ :=
      check_source_retained_sock hM config (sock := bound) (shape.1 ▸ tx)
    obtain rfl := Library.ok_inj (check.symm.trans check')
    exact ⟨_, _, access.row_mut, rfl, wait.trans shape.2, length.trans (congrArg _ shape.1), queue'⟩

/-- **`Udp::bind_at` on a free row of the retained state**: it answers, and the retained state goes on
with one bind event. Nothing queued on any row leaves its queue. -/
theorem RetainedUdpBundleState.bind_at {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsBa mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) (lf : LayerFactsOf c₀ facts₀)
    {slot : Usize} (free : Free (uRowsBa mem) s.rows slot) (req : BindRequest) (out : Slice U8) :
    ∃ answer next q' es, Udp.bind_at mem s slot req = ok (answer, next) ∧
      RetainedUdpBundleState mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))),
          .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]) q' tagged ∧
      q'.live = q.live ∧
      Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.Plain := by
  obtain ⟨shadow, alike, sim⟩ := st.body.toEmptyTxSim rows
  obtain ⟨g, view⟩ := sim.rows
  have inside : slot.val < n.val := by
    obtain ⟨sock, read, _⟩ := free
    by_contra past
    exact nomatch Library.ok_inj (read.symm.trans (rows.past _ _ slot alike.count1 (by omega)))
  obtain ⟨answer, next₀, native⟩ := bind_at_sim_from_rows mem hM rows st.body.config.cfg_ok sim view
    ((free_iff_sameNonTx rows alike inside).mp free) req out
  obtain ⟨next, ran⟩ := bind_at_returns hM rows st.body alike free native.returns
  obtain ⟨event, udp', sending, run', kept', sim', slot', went⟩ := st.bind_history lf native.after
  have pair := udp_bind_at_sameNonTx rows alike ran native.returns
  have frame := bind_at_frame rows ran
  refine ⟨answer, next, _, _, ran, ⟨run', kept', ?_, slot'⟩, rfl, went⟩
  have unwritten : next.rows = s.rows → RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) next
      { q.res with udp := udp' } (ups (projectUdpHistory (h ++ [.above (.call (.inl (.Bind req, out))),
        .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]))) n tagged := by
    intro stays
    refine st.body.of_nonTxSim rows sim' pair.rows (stays ▸ SameSendQueues.refl rows s.rows) sending ?_
    rw [pair.fields]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sock, read, _⟩ := free
  have queue : ∃ es met pay, RetainedTxQueue mem (cfgWithLive c₀ q.live) udp'.host.ports
      udp'.host.bootstrap sock.tx (pendingAtRow slot tagged) es met pay := by
    obtain ⟨es, met, pay, tx⟩ := (st.body.fifo slot sock inside read).tx
    exact ⟨es, met, pay, tx.view, tx.cap, tx.sends.imp fun _ _ sent => sent.with_ports_boots⟩
  have written : (∃ back new, (uRowsBa mem).row_mut s.rows slot = ok (some sock, back) ∧
      next.rows = back (some new) ∧ new.wait_v6 = sock.wait_v6 ∧ new.tx.len = sock.tx.len ∧
      ∃ es met pay, RetainedTxQueue mem (cfgWithLive c₀ q.live) udp'.host.ports udp'.host.bootstrap new.tx
        (pendingAtRow slot tagged) es met pay) →
      RetainedUdpNormalBody mem (cfgWithLive c₀ q.live) next
        { q.res with udp := udp' } (ups (projectUdpHistory (h ++ [.above (.call (.inl (.Bind req, out))),
          .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]))) n tagged := by
    rintro ⟨back, new, access, rowsNow, wait, length, queue'⟩
    have agree : SameNonTxRows mem n (back (some new)) next₀.rows := rowsNow ▸ pair.rows
    have fields₀ : s.source4 = next₀.source4 ∧ s.source6 = next₀.source6 ∧
        s.size4_max = next₀.size4_max ∧ s.size6_max = next₀.size6_max ∧
        s.addresses = next₀.addresses ∧ s.send_error = next₀.send_error ∧
        s.send_error_at = next₀.send_error_at ∧ s.bootstrap = next₀.bootstrap ∧
        s.ephemeral_key = next₀.ephemeral_key := by
      rw [pair.fields, frame.fields]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have body := bind_free_row_body rows st.body sim' inside read access wait length queue' agree sending
      next.ephemeral_binds (by rw [pair.fields]) fields₀
    rw [← rowsNow, ← frame.fields] at body
    exact body
  cases (bind_at_effect mem _ _ _ _ _).mp ran with
  | invalid | missing | occupied | noPort | inUse => exact unwritten rfl
  | named _ _ _ _ _ write => exact written (bind_row_queue hM rows st.body.config read queue write)
  | drawn _ _ _ _ _ _ write =>
    exact written (bind_row_queue hM rows (s := drewPort s) st.body.config read queue write)

#print axioms RetainedUdpBundleState.bind_at

end StackGlue.Poll
