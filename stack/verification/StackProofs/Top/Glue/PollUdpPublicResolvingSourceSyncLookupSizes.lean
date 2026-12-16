import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupFailed

/-! # New size limits, and the source check after them -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- `c` at new size limits, as the run records it. -/
def publicSourceSized (c : Cfg) (z4 z6 : Usize) : UdpLiveCfg := (UdpLiveCfg.ofCfg c).withSizes z4 z6

theorem cfgWithLive_sized (c₀ : Cfg) (live : Option UdpLiveCfg) (z4 z6 : Usize) :
    cfgWithLive c₀ (some (publicSourceSized (cfgWithLive c₀ live) z4 z6)) =
      { cfgWithLive c₀ live with z4 := z4, z6 := z6 } := by
  cases live <;> rfl

theorem publicSourceSyncRechecks_model (live : UdpLiveCfg) (gone : Usize → Nat) (entries : List PublicSourceEntry) :
    (publicSourceSyncRechecks live gone entries).model = [] := by
  unfold publicSourceSyncRechecks
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    rw [List.filterMap_cons]
    split
    · exact ih
    · rename_i event eq
      split at eq
      · cases eq
      · split at eq <;> first
          | cases eq; done
          | (obtain rfl := Option.some.inj eq; exact ih)

section Sizes

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceBody.with_sizes {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (z4 z6 : Usize) :
    PublicSourceBody mem { c with z4 := z4, z6 := z6 } { s with size4_max := z4, size6_max := z6 } q ups n tagged
      entries lookups refusal :=
  { b with
    config := ⟨b.config.source4, b.config.source6, rfl, rfl, b.config.addresses, b.config.send_error,
      { b.config.cfg_ok with }⟩
    boot := ⟨b.boot.mode, fun p => by
        rw [b.boot.ports p]
        constructor <;> rintro ⟨i, sock, hb, hp⟩ <;>
          exact ⟨i, sock, ⟨hb.lt, hb.row, hb.bound, hb.acquiring, hb.boot⟩, hp⟩,
      b.boot.acquiring⟩
    queuedPhase := fun e he => by
      have old := b.queuedPhase e he
      cases e <;> exact old
    report := b.report
    fifo := fun i sock hi hR => by
      obtain ⟨handle, ⟨esR, metR, payR, rx⟩, es, met, pay, tx⟩ := b.fifo i sock hi hR
      exact ⟨handle, ⟨esR, metR, payR, ⟨rx.view, rx.cap, rx.datagrams, rx.unbound, rx.held⟩⟩,
        es, met, pay, tx.view, tx.cap, tx.tracked, tx.ordinary.imp fun _ _ sent => sent.with_sizes, tx.plain⟩ }

/-- The new limits are written. -/
theorem PublicSourceDraining.with_sizes {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr} {u : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    (st : PublicSourceDraining mem c₀ facts₀ n s4 s6 ad u l h q tagged entries lookups) (z4 z6 : Usize) :
    PublicSourceDraining mem c₀ facts₀ n s4 s6 ad { u with size4_max := z4, size6_max := z6 }
      (l ++ [.configured (.configure (publicSourceSized (cfgWithLive c₀ q.live) z4 z6))]) h
      { q with live := some (publicSourceSized (cfgWithLive c₀ q.live) z4 z6) } tagged entries lookups := by
  refine ⟨st.base.configured _, ?_, ?_⟩
  · rw [show ({ q with live := some (publicSourceSized (cfgWithLive c₀ q.live) z4 z6) } : RunWithConfig).live =
      some (publicSourceSized (cfgWithLive c₀ q.live) z4 z6) from rfl, cfgWithLive_sized]
    exact st.body.with_sizes z4 z6
  · rw [show ({ q with live := some (publicSourceSized (cfgWithLive c₀ q.live) z4 z6) } : RunWithConfig).live =
      some (publicSourceSized (cfgWithLive c₀ q.live) z4 z6) from rfl, cfgWithLive_sized]
    exact st.checks

/-- With no report owed no first entry of a row has a failed lookup. -/
theorem PublicSourceState.none_failed {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (free : u.send_error = none) :
    NoFailedLookupBelow mem u.rows n.val := by
  intro i sock inside read live failed
  have head := st.body.heads i sock inside read live
  split at head
  · rw [failed] at head
    obtain ⟨hop, lost⟩ := ColdWildcardLookup.native_failed head.symm
    exact st.lookupSound free i hop lost
  · obtain ⟨packet, first, status⟩ := head
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    have member : packet ∈ q.res.pending := by
      rw [← st.body.queueMap]
      obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (Option.mem_def.mpr first))
      split at eq
      · obtain rfl := Option.some.inj eq; exact List.mem_map_of_mem he
      · cases eq
    have sound := st.slotSound free (st.body.free free).2 packet member
    rw [debt] at sound; cases sound

end Sizes

end StackGlue.Poll
