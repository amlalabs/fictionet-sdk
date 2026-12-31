import UdpLayer.Effect.Pull
import UdpLayer.Lemmas.Memory
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.HeldRefusal
import UdpLayer.Lemmas.Sim.Ready
import UdpLayer.Lemmas.Sim.RowSends

/-! # The datagram a socket sends next

`NextSend` names it, with the send it stands for. `NextSend.can_go` says how
`pull` and `prepare` judge it: it can go (`GoesFrom`), or `unsendable` drops it
for a reason `rfc/udp` allows. `NextSend.refused` is that drop: it takes the
send out of its queue and checks the socket's sources again. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Socket `at_` of the rows `table`, `sock`, sends the datagram `m` next: it
is behind those that wait, and stands for the send `taken`. The socket's queue
reads as `es`, `met`, `pay`; `g` are the sends of each row. -/
structure NextSend (c : Cfg) (table : R) (n : Usize) (g : Nat → List Udp.Host.Taken) (at_ : Usize) (sock : Socket M P)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) (m : Meta) (taken : Udp.Host.Taken) : Prop where
  /-- The socket is one of the first `n` rows. -/
  within : at_.val < n.val
  /-- The socket. -/
  read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row table at_ = ok (some sock)
  /-- Its send queue. -/
  queue : TxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c sock.tx (g at_.val) es met pay
  /-- The datagram. -/
  place : es[sock.waiting.val]? = some m
  /-- Its send. -/
  here : (g at_.val)[sock.waiting.val]? = some taken
  /-- The datagram stands for it. -/
  send : SendOf c pay.val m taken

variable {mem} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n at_ : Usize}
  {g : Nat → List Udp.Host.Taken} {sock : Socket M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {m : Meta}
  {taken : Udp.Host.Taken}

/-- **Whose turn it is at `now`**: a socket with a datagram that does not wait,
or none when all wait. -/
theorem next_turn (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n) (now : U64) :
    ∃ turn s1, NextTurn mem s now turn s1 ∧ Retried mem s n now s1 ∧
      (s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now) ∧
      match turn with
      | some at_ => UdpLayerRfc.QueuedAt mem s1.rows n at_
      | none => AllWait mem s1.rows n := by
  obtain ⟨s1, run, retried, current⟩ := retry_at_spec rows sim.count now
  obtain ⟨turn, next, found⟩ := next_sender_spec mem s1 n (retried.sim rows sim).count fun i =>
    let ⟨slot, _, access⟩ := rows.law.agree s1.rows i
    ⟨slot, access.row⟩
  exact ⟨turn, s1, ⟨run, next⟩, retried, current, found⟩

/-- `next_sender`'s row sends a datagram next. -/
theorem next_send (found : UdpLayerRfc.QueuedAt mem s.rows n at_) (view : RowsWithSends mem c s q ups n g) :
    ∃ sock es met pay m taken, NextSend mem c s.rows n g at_ sock es met pay m taken := by
  obtain ⟨sock, read, queued⟩ := found.queued
  obtain ⟨es, met, pay, queue⟩ := (view.1 at_ sock found.below read).tx
  have here : sock.waiting.val < es.length := queue.view.len ▸ queued
  have there := queue.sends.length_eq ▸ here
  exact ⟨sock, es, met, pay, _, _, found.below, read, queue, List.getElem?_eq_getElem here,
    List.getElem?_eq_getElem there, queue.sends.get here there⟩

/-- The datagram behind those that wait in a row's send queue stands for a send. -/
theorem next_send_at (within : at_.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows at_ = ok (some sock))
    (queue : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay)
    (place : es[sock.waiting.val]? = some m) (view : RowsWithSends mem c s q ups n g) :
    ∃ taken, NextSend mem c s.rows n g at_ sock es met pay m taken := by
  obtain ⟨_, _, _, held⟩ := (view.1 at_ sock within read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det queue held.view
  obtain ⟨here, rfl⟩ := List.getElem?_eq_some_iff.1 place
  have there := held.sends.length_eq ▸ here
  exact ⟨_, within, read, held, place, List.getElem?_eq_getElem there, held.sends.get here there⟩

theorem NextSend.first (next : NextSend mem c s.rows n g at_ sock es met pay m taken) : Udp.first mem s at_ = ok (some m) :=
  (first_effect mem s at_ (some m)).2 (.socket next.read (by rw [at_view _ _ _ _ next.queue.view, next.place]))

/-- What `fits_family` refuses does not fit `rfc/udp`'s limit. -/
theorem NextSend.not_fits (sim : Sim mem c s q ups n) (next : NextSend mem c s.rows n g at_ sock es met pay m taken)
    (large : fits_family m.remote m.len s.size4_max s.size6_max = ok false) (ended : Bool) :
    ¬ Udp.Host.SendFits (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap taken.req) ended) taken.req := by
  have send := next.send
  obtain ⟨o, out⟩ := send.outbound
  have inside : m.offset.val + m.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds next.queue.view.layout (UdpQueue.run m)
      (List.mem_map_of_mem (List.mem_of_getElem? next.place))
  have length : taken.req.data.length = m.len.val := by
    rw [← send.data, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have family : taken.req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← send.destination]; cases m.remote <;> rfl
  have limit : (sendFactsOf c q.host.ports q.host.bootstrap taken.req).mmsS =
      (match m.remote with | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
    show (if taken.req.destination.isV4 then c.z4.val else c.z6.val) = _
    rw [family]
    cases m.remote <;> simp [sim.config.size4_max, sim.config.size6_max]
  have refused := not_fits_rfc m.remote m.len s.size4_max s.size6_max (by simp [large]) _ taken.req family length
    send.no_options.1 (by rw [← out.src_port]; scalar_tac) (by rw [← send.dst_port]; scalar_tac) rfl rfl limit
  cases ended <;> exact refused

/-- A send from 0.0.0.0 whose permission no socket on its port holds any more
may not go. -/
private theorem NextSend.not_local (sim : Sim mem c s q ups n)
    (next : NextSend mem c s.rows n g at_ sock es met pay m taken)
    (unspecified : (unspecOf m.entry && acquiringOf c.boot) = true)
    (lost : ¬ ((bootOf m.entry && acquiringOf c.boot) = true ∧
      BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m)) :
    Udp.Host.RefusalAllowed (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap taken.req) taken.ended) taken.req
      .sourceNotLocal := by
  have send := next.send
  obtain ⟨o, out⟩ := send.outbound
  simp only [Bool.and_eq_true] at unspecified
  obtain ⟨zero, boot, asked⟩ : (toAddress m.local).zero = true ∧
      bootSendOf .Acquiring m.local m.remote = true ∧ taken.req.source = some (toAddress m.local) := by
    rcases out.source with checked | boot | revoked
    · have marked := unspecified.1
      have specified := checked.specified
      have not_revoked := checked.not_revoked
      rw [out.entry] at marked
      generalize o.check = check at marked specified not_revoked
      cases check <;> simp_all [unspecOf]
    · exact ⟨boot.zero, boot.boot_send, boot.asked⟩
    · exact ⟨revoked.boot.zero, revoked.boot.boot_send, revoked.boot.asked⟩
  have no_permission : (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap taken.req) taken.ended).bootstrap = false := by
    cases ended : taken.ended with
    | true => rfl
    | false =>
      have marked := bootOf_of_not_revoked unspecified.1 (send.ended.symm.trans ended)
      show (sendFactsOf c q.host.ports q.host.bootstrap taken.req).bootstrap = false
      simp only [sendFactsOf, Bool.eq_false_iff]
      intro held
      obtain ⟨p, listed, port⟩ := List.any_eq_true.1 held
      obtain ⟨i, other, bound, rfl⟩ := (sim.boot.ports p).1 listed
      have same_ : other.port = o.srcPort := UScalar.eq_of_val_eq (by
        rw [out.src_port]
        simpa [portOfSock] using port)
      refine lost ⟨by simp [marked, unspecified.2], boot, i, other, bound.lt, bound.row, ?_, ?_, bound.acquiring⟩
      · rw [out.entry, same_]; rfl
      · rw [out.entry]
        exact fun none_ => bound.bound (same_.trans none_)
  refine ⟨toAddress m.local, asked, ?_⟩
  rintro (⟨_, _, not_zero⟩ | initializing)
  · rw [zero] at not_zero; cases not_zero
  · simp [Udp.Host.InitializationSend, no_permission] at initializing

/-- **How `pull` and `prepare` judge the datagram.** It can go; or `unsendable`
finds its source gone or the datagram too large, and `rfc/udp` allows that
refusal. It never waits for an address. -/
theorem NextSend.can_go (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (next : NextSend mem c s.rows n g at_ sock es met pay m taken) :
    ∃ can, CanGo mem s m can ∧
      (can = true → fits_family m.remote m.len s.size4_max s.size6_max = ok true ∧
        ∃ initializing, GoesFrom mem s n m m.local initializing ∧
          unspecified_source mem m s.bootstrap = ok initializing) ∧
      (can = false → ∃ notLocal, Verdict mem s at_ m false notLocal ∧
        Udp.Host.RefusalAllowed (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap taken.req) taken.ended)
          taken.req (udpSendRefusalOf (if notLocal then .SourceNotLocal else .DoesNotFit))) := by
  have mode := sim.boot.mode
  have reads (i : Usize) : ∃ slot, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok slot :=
    let ⟨slot, _, access⟩ := rows.law.agree s.rows i
    ⟨slot, access.row⟩
  have copied := (first_copy_ok mem s at_ (some m)).2 next.first
  have source : unspecified_source mem m s.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
    rw [← UdpLayerMemory.with_boot mem mode]
    exact unspecified_source_spec mem c.boot m s.bootstrap sim.bootstrapMode
  obtain ⟨fits, judged, _⟩ := fits_family_ok m.remote m.len s.size4_max s.size6_max
  cases unspecified : unspecOf m.entry && acquiringOf c.boot with
  | true =>
    rw [unspecified] at source
    obtain ⟨can, asked, goes⟩ : ∃ can, Udp.sendable_unspecified mem s m = ok can ∧
        (can = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧
          BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n m ∧
          fits_family m.remote m.len s.size4_max s.size6_max = ok true) := by
      rw [← UdpLayerMemory.with_boot mem mode]
      exact sendable_unspecified_spec mem c.boot s sim.bootstrapMode m n sim.count reads
    refine ⟨can, .acquiring source asked, fun yes => ?_, fun no => ⟨fits, .unspecified copied source judged, ?_⟩⟩
    · obtain ⟨marked, held, small⟩ := goes.1 yes
      simp only [Bool.and_eq_true] at marked
      refine ⟨small, true, .inr ⟨rfl, rfl, marked.1, ?_, held⟩, source⟩
      rw [mode]
      cases boot : c.boot with
      | Acquiring => rfl
      | Off => rw [boot] at marked; cases marked.2
    · cases fits with
      | false => exact next.not_fits sim judged _
      | true =>
        refine next.not_local sim unspecified fun ⟨marked, held⟩ => ?_
        rw [no] at goes
        cases goes.2 ⟨marked, held, judged⟩
  | false =>
    rw [unspecified] at source
    obtain ⟨o, out⟩ := next.send.outbound
    have checked : CheckedSource c m o.check := by
      rcases out.source with checked | boot | revoked
      · exact checked
      · rw [out.entry, boot.unspecified, boot.acquiring] at unspecified
        cases unspecified
      · rw [out.entry, revoked.revoked, revoked.boot.acquiring] at unspecified
        cases unspecified
    obtain ⟨can, asked, goes⟩ := sendable_spec mem s m
    refine ⟨can, .sourced source asked, fun yes => ⟨(goes.1 yes).2, false, .inl ⟨rfl, fun b is => ?_, ?_⟩, source⟩,
      fun no => ?_⟩
    · rw [← Library.ok_inj (mode.symm.trans is)]
      exact unspecified
    · rw [sim.config.source4, sim.config.source6]
      exact checked.resolved
    · have large : fits_family m.remote m.len s.size4_max s.size6_max = ok false := by
        cases fits with
        | false => exact judged
        | true =>
          rw [no] at goes
          refine (Bool.false_ne_true (goes.2 ⟨?_, judged⟩)).elim
          rcases checked.held with own | other
          · exact .inr (by rw [sim.config.source4, sim.config.source6]; exact own)
          · exact .inl (by rw [out.entry, other.2]; rfl)
      exact ⟨false, .specified copied source (held_source_false_of_unfit mem s m c.addrs sim.config.addresses large)
        large, next.not_fits sim large _⟩

/-- **Taking the datagram out of its queue**, whatever is chosen or owed to the
application then. -/
theorem NextSend.removed
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (view : RowsWithSends mem c s q ups n g) (next : NextSend mem c s.rows n g at_ sock es met pay m taken)
    (turn chosen : Usize) (error : Option Nr) (error_at : Usize) (sent : Nat) (errors : List StackBoundary.SendRefusal)
    (errs : errors = match error with | none => [] | some f => [ipSendRefusalOf f]) (owed : errors.length ≤ sent) :
    ∃ back tx sending,
      let s' : Udp X M P R AD := { s with rows := back (some { sock with tx }), turn, chosen, send_error := error
                                          send_error_at := error_at }
      let after : Udp.Host.Run := { q with host := { q.host with sent }, sending, errors }
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut s.rows at_ = ok (some sock, back) ∧
      Queue.remove mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst sock.tx sock.waiting = ok tx ∧
      ConsumedSend mem c s s' q after ups n g taken at_ sock.waiting.val sock { sock with tx } ∧
      Sim mem c s' after ups n := by
  obtain ⟨slot, back, access⟩ := rows.law.agree s.rows at_
  obtain rfl := Library.ok_inj (access.row.symm.trans next.read)
  obtain ⟨here, _⟩ := List.getElem?_eq_some_iff.1 next.place
  obtain ⟨tx, _, _, _, out⟩ := remove_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
    mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP next.queue.view here
  obtain ⟨_, sending, _, consumed, after⟩ := sim_remove rows sim view next.within access.row access.row_mut
    next.queue.view here out id turn chosen error error_at sent errors errs owed
  obtain rfl := Option.some.inj (consumed.here.symm.trans next.here)
  exact ⟨back, tx, sending, access.row_mut, out.call, consumed, after⟩

/-- **`unsendable` drops the datagram** when its source is not held: its send
leaves the sends taken, and the socket's sources are checked again. -/
theorem NextSend.refused
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (view : RowsWithSends mem c s q ups n g) (next : NextSend mem c s.rows n g at_ sock es met pay m taken)
    {notLocal : Bool} (verdict : Verdict mem s at_ m false notLocal) :
    ∃ s' sending new, Udp.unsendable mem s at_ = ok (answerOf at_ m false notLocal, s') ∧
      ConsumedSend mem c s s' q { q with sending } ups n g taken at_ sock.waiting.val sock new ∧
      Sim mem c s' { q with sending } ups n := by
  obtain ⟨back, tx, sending, write, drop, consumed, after⟩ := next.removed hM hP rows sim view s.turn s.chosen
    s.send_error s.send_error_at q.host.sent q.errors sim.errs sim.sentBound
  obtain ⟨slot, back', access'⟩ := rows.law.agree (back (some { sock with tx })) at_
  obtain rfl := Library.ok_inj (access'.row.symm.trans ((consumed.rows at_).trans (ite_eq_left rfl)))
  obtain ⟨checked, check, kept⟩ := sim_check_source hM rows after consumed.left next.within access'.row access'.row_mut
  refine ⟨_, sending, checked, unsendable_of_run mem (.checked verdict
    (.dropped ((refuse_effect mem s at_ _).2 (.dropped write drop))) (.some access'.row_mut ?_)),
    consumed.then_kept rfl kept, kept.sim⟩
  show Socket.check_source _ _ _ _ _ _ s.source4 s.source6 s.addresses = _
  rw [sim.config.source4, sim.config.source6]
  exact check

end UdpLayerSim
