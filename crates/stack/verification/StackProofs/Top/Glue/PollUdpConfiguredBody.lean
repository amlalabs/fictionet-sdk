import StackProofs.Top.Glue.PollUdpRetainedBundleState

/-! # The retained state whose queued sends all fit

`UdpSizeNormalBody` asks that every queued send has the source the settings of now pick. With the
retained state and `FittingSourcesSuit` that holds of every queued send that fits; a send that does
not fit may stay queued with a source that is gone, until its turn comes and it is refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

/-- A queued send whose reported source suits the settings is one the settings give that source. -/
theorem RetainedSendOf.toSendOf {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {pay : List U8} {m : Meta} {ps : Udp.Host.PendingSend}
    (sends : RetainedSendOf c ports boots pay m ps)
    (suits : SourceSuits c ps.request (toAddress m.local)) : SendOf c pay m ps.taken := by
  obtain ⟨o, entry, src_port, tos, ttl, df, kind⟩ := sends.outbound
  have source : CheckedSource c m o.check ∨ BootSource c m ps.request o.check ∨
      RevokedSource c m ps.request o.check := by
    rcases kind with boot | revoked | ⟨held, checked, _⟩ | ⟨_, notZero, gone, _⟩
    · exact .inr (.inl boot)
    · exact .inr (.inr revoked)
    · exact .inl (held ▸ checked)
    · rcases suits with ⟨_, _, zero⟩ | ⟨held, _⟩
      · rw [notZero] at zero; cases zero
      · exact (gone held).elim
  have picked : Udp.Host.sendSource (sendFactsOf c [] [] ps.request) ps.request =
      some (toAddress m.local) := by
    rcases suits with ⟨named, _⟩ | ⟨_, picked⟩
    · simp only [Udp.Host.sendSource, named]
    · exact picked
  exact { outbound := ⟨o, ⟨entry, src_port, tos, ttl, df, source⟩⟩, destination := sends.destination
          dst_port := sends.dst_port, data := sends.data, no_options := sends.no_options
          reported := sends.reported, source := picked, fits := sends.fits, ended := sends.ended }

/-- A send queued on a row is one of the run's. -/
theorem RetainedUdpNormalBody.row_sending {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (b : RetainedUdpNormalBody mem c s q ups n tagged)
    {i : Usize} {ps : Udp.Host.PendingSend} (queued : ps ∈ pendingAtRow i tagged) :
    ps.taken ∈ q.udp.sending := by
  simp only [pendingAtRow, List.mem_filterMap] at queued
  obtain ⟨entry, inside, own⟩ := queued
  split at own
  · obtain rfl := Option.some.inj own
    rw [← b.agrees, ← b.queueMap]
    exact List.mem_map_of_mem (List.mem_map_of_mem inside)
  · cases own

/-- Every queued send has a reported source. -/
theorem RetainedUdpNormalBody.reported {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (b : RetainedUdpNormalBody mem c s q ups n tagged)
    {t : Udp.Host.Taken} (queued : t ∈ q.udp.sending) : ∃ a, t.source = some a := by
  rw [← b.agrees, ← b.queueMap, List.map_map] at queued
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp queued
  obtain ⟨below, sock, at_⟩ := b.tagPresent entry inside
  obtain ⟨es, met, pay, tx⟩ := (b.fifo entry.1 sock below at_).tx
  have own : entry.2 ∈ pendingAtRow entry.1 tagged :=
    List.mem_filterMap.mpr ⟨entry, inside, by simp⟩
  obtain ⟨k, here, found⟩ := List.getElem_of_mem own
  have send := (List.forall₂_iff_get.mp tx.sends).2 k (tx.sends.length_eq ▸ here) here
  exact ⟨_, (congrArg (fun ps => ps.taken.source) found).symm.trans send.reported⟩

/-- **When every queued send fits, the retained state and `FittingSourcesSuit` give
`UdpSizeNormalBody`.** -/
theorem RetainedUdpNormalBody.toSizeNormalBody {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} (b : RetainedUdpNormalBody mem c s q ups n tagged)
    (suits : FittingSourcesSuit c q.udp.sending)
    (fits : ∀ t ∈ q.udp.sending, Udp.Host.SendFits (sendFactsOf c [] [] t.req) t.req) :
    UdpSizeNormalBody mem c s q ups n tagged := by
  have row : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        c q.udp ups i sock ((pendingAtRow i tagged).map Udp.Host.PendingSend.taken) := by
    intro i sock inside at_
    obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock inside at_
    refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, ?_⟩
    rw [List.forall₂_map_right_iff]
    have queued := fun ps (inside : ps ∈ pendingAtRow i tagged) => b.row_sending inside
    generalize pendingAtRow i tagged = pending at tx queued
    have sends := tx.sends
    clear tx
    induction sends with
    | nil => exact .nil
    | cons first _ rest =>
      have mem_ := queued _ List.mem_cons_self
      exact .cons (first.toSendOf (suits _ mem_ (fits _ mem_) _ first.reported))
        (rest fun ps inside => queued ps (List.mem_cons_of_mem _ inside))
  exact
    { sim :=
        { config := b.config, ephemeral := b.ephemeral, count := b.count, slots := b.slots
          ports := b.ports, nodup := b.nodup, apart := b.apart, heldPorts := b.heldPorts
          errs := b.errs, sentBound := b.sentBound
          rows := ⟨fun k => tagged.filterMap fun e => if e.1.val = k then some e.2.taken else none,
            fun i sock inside at_ => by
              beta_reduce; rw [filterMap_row_eq_pendingAtRow]; exact row i sock inside at_,
            fun i inside none_ => by
              beta_reduce; rw [filterMap_row_eq_pendingAtRow, (b.emptyRow i inside none_).1]
              exact ⟨rfl, (b.emptyRow i inside none_).2⟩,
            b.perm⟩
          far := b.far, boot := b.boot, bootstrapMode := b.bootstrapMode }
      agrees := b.agrees, queueMap := b.queueMap, heads := b.heads, fifo := row
      tailsReady := b.tailsReady, tagPresent := b.tagPresent, emptyReady := b.emptyReady }

#print axioms RetainedUdpNormalBody.toSizeNormalBody

end StackGlue.Poll
