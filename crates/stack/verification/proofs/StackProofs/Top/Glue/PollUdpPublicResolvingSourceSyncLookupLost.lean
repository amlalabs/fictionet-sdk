import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupHead
import UdpLayer.Top.QueueFailedV6

/-! # One datagram whose IPv6 lookup failed leaves its queue

Native `queue_failed_v6` takes at most one, from any place in a queue, and its report is owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The datagram whose lookup failed left. -/
theorem PublicSourceLookupsLogged.lost {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log) (lost : PublicSourceLost) :
    PublicSourceLookupsLogged (lost.entries entries) log := by
  cases lost with
  | nothing => exact old
  | entry | packet => exact old.left _ _

variable {UM U P Rows Addr : Type}

/-- What `queue_failed_v6`, from `u` to `u'`, took of the entries and of the ordinary packets `tagged`. -/
inductive PublicSourceScan (u u' : Udp UM U P Rows Addr) (entries : List PublicSourceEntry)
    (tagged : List (Usize × Udp.Host.PendingSend)) :
    PublicSourceLost → List (Usize × Udp.Host.PendingSend) → Prop
  | nothing (same_ : u' = u) : PublicSourceScan u u' entries tagged .nothing tagged
  | entry {e : PublicSourceEntry} {hop : U128} (free : u.send_error = none)
      (owed : u'.send_error = some .AddressUnreachable6) (queued : e ∈ entries) (failed : e.wait = .failed hop) :
      PublicSourceScan u u' entries tagged (.entry e hop) tagged
  | packet {slot : Usize} {k : Nat} {earlier later : List (Usize × Udp.Host.PendingSend)}
      {packet : Udp.Host.PendingSend} (free : u.send_error = none)
      (owed : u'.send_error = some .AddressUnreachable6) (at_ : u'.send_error_at = slot)
      (split : tagged = earlier ++ (slot, packet) :: later) (ordinary : publicSourceAt entries slot k = false)
      (place : (pendingAtRow slot earlier).length = publicOrdinaryBefore entries slot k) :
      PublicSourceScan u u' entries tagged (.packet slot k) (earlier ++ later)

variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
  {u u' : Udp UM U P Rows Addr} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
  {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}

/-- While no queued datagram's lookup has failed, no packet of the run and no entry says that one did. -/
theorem PublicSourceBody.none_failed {c : Cfg} {ups : List Up'} {q : Udp.Host.RunWithResolution}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c u q ups n tagged entries refusal)
    (clean : ∀ (i : Usize) sock es met pay, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
      ∀ m ∈ es, m.wait_v6 ≠ .Failed) :
    q.ReportSlotSound ∧ ∀ e ∈ entries, ∀ hop, e.wait ≠ .failed hop := by
  constructor
  · intro _ packet queued
    rw [← b.queueMap] at queued
    obtain ⟨⟨i, _⟩, here, rfl⟩ := List.mem_map.mp queued
    obtain ⟨inside, sock, read⟩ := b.tagPresent _ here
    obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
    obtain ⟨k, lt, is_⟩ := List.getElem_of_mem (mem_pendingAtRow.mpr here)
    have sent := queue.ordinary.get (queue.ordinary.length_eq ▸ lt) lt
    rw [List.get_eq_getElem, List.get_eq_getElem, is_] at sent
    exact sent.waits.clean (clean i sock es met pay inside read queue.view _
      (mem_of_publicOrdinaryFrom (List.getElem_mem _)))
  · intro e he hop failed
    obtain ⟨inside, sock, read⟩ := b.present e he
    obtain ⟨es, met, pay, queue⟩ := (b.fifo _ sock inside read).tx
    obtain ⟨m, get, entry⟩ := queue.tracked e he rfl
    exact clean _ sock es met pay inside read queue.view m (List.mem_of_getElem? get)
      (entry.wait.trans (by rw [failed]; rfl))

/-- With no report owed, `queue_failed_v6` takes nothing, or one datagram, whose report is then owed. -/
theorem PublicSourceDraining.queue_failed (storage : UdpStorageLaws mem)
    (st : PublicSourceDraining mem c₀ facts₀ n u l h q tagged entries) (free : u.send_error = none)
    (run : Udp.queue_failed_v6 mem u = ok u') :
    ∃ lost q' tagged', PublicSourceScan u u' entries tagged lost tagged' ∧
      PublicSourceState mem c₀ facts₀ n u' (l ++ lost.events) h q' tagged' (lost.entries entries)
        (lost.refusal none) := by
  have laws := udpRowsOkOfLawful storage.rows
  have b : PublicSourceBody mem (cfgWithLive c₀ q.live) u q.res (publicUdpPortHistory h) n tagged entries none := by
    have b := st.body
    rwa [show ({ u with send_error := none } : Udp UM U P Rows Addr) = u by rw [← free]] at b
  obtain ⟨_, ran, report⟩ := queue_failed_v6_spec mem (.of_chain storage.metas) (.of_chain storage.payload) laws b.count
    b.reads.views
  obtain rfl := Library.ok_inj (ran.symm.trans run)
  cases report with
  | full owed => exact (owed free).elim
  | none clean =>
    refine ⟨.nothing, q, tagged, .nothing rfl, ?_⟩
    obtain ⟨slot, looks⟩ := b.none_failed clean
    rw [show l ++ PublicSourceLost.nothing.events = l from List.append_nil l]
    exact ⟨st.base.run, st.base.kept, b, fun _ => slot, fun _ => looks, st.checks⟩
  | @dropped i before waiting sock back es es' met met' pay pay' tx _ inside read write view failed out _ =>
    have one := OneRow.of_write laws (new := { sock with tx, waiting }) write
    have w := UdpSendRowWritten.of_tx one
      (.of_reads view.hmeta view.hpay out.view.hmeta out.view.hpay out.places out.size)
    obtain ⟨m, get, wait⟩ := Option.map_eq_some_iff.mp failed
    have here := (List.getElem?_eq_some_iff.mp get).1
    have queued : UdpQueuedAt mem u i before.val sock es met pay m := ⟨read, view, get⟩
    have checks := st.checks.queue_written one
    cases ordinary : publicSourceAt entries i before.val with
    | true =>
      obtain ⟨e, member, rfl, place⟩ := publicSourceAt_iff.mp ordinary
      obtain ⟨hop, waits⟩ := UdpLookup.failed_of_native
        ((b.front member (by rw [place]; exact queued)).1.wait.symm.trans wait)
      have owes := (b.left inside w view here out (.refl b.agrees b.queueMap e.slot)
        (publicPending_entry _ ordinary).1.symm).owes (occ := e.occ) free inside ⟨_, one.written⟩ u.turn u.chosen
        .AddressUnreachable6
      rw [← place] at owes
      refine ⟨.entry e hop, q, tagged, .entry free rfl member waits, ?_⟩
      rw [show l ++ (PublicSourceLost.entry e hop).events = l from List.append_nil l]
      exact ⟨st.base.run, st.base.kept, owes, nofun, nofun, checks⟩
    | false =>
      obtain ⟨earlier, packet, later, rfl, place, sent, _⟩ := b.ordinary_front inside queued ordinary
      obtain ⟨_, debt⟩ := EntryResolution.failed_token (wait ▸ sent.waits)
      obtain ⟨runs, pending⟩ := PublicSourceRunStep.left (q := q.res) (packet := packet) (later := later) ordinary place
      have owes := (b.left inside w view here out runs pending).with_owed u.turn u.chosen i
        (some .AddressUnreachable6) (errors := [.addressUnreachable6]) (sent := q.res.udp.host.sent + 1)
        (Nat.succ_le_succ (Nat.zero_le _)) rfl
      have ran := st.base.refill b.agrees b.queueMap debt (b.free free).2
      exact ⟨.packet i before.val, coldWildcardLookupRefused q (earlier ++ later), earlier ++ later,
        .packet free rfl rfl rfl ordinary place, ran.run, ran.kept, owes, nofun, nofun, checks⟩

#print axioms PublicSourceDraining.queue_failed

end StackGlue.Poll
