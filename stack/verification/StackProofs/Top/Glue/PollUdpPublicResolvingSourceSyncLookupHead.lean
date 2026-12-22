import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressFront
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLeave

/-! # The state while native code takes entries off rows and reports them

Native code takes one entry, holds its report in the slot, and hands it up by the
next pull. `PublicSourceDraining` puts both together: it is the state with every
report handed up, whatever the slot holds. So each entry taken is one step
(`PublicSourceDraining.drop`), for a failed lookup and for a size change. `s4`,
`s6` and `ad` are the sources the state was last true at, and `c` is the configuration with them.
The run may already have new sources: native code writes those first, and reads each queued
entry's source again only at the end of the sync. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem PublicSourceDrop.leftLog_model (d : PublicSourceDrop) : d.leftLog.model = [] := by
  obtain ⟨_, _, _, _ | ⟨_ | _⟩, ⟨_ | _⟩ | _⟩ := d <;> rfl

/-- Only an ordinary packet's report is in the model's history. -/
theorem PublicSourceDrop.log_model (d : PublicSourceDrop) : d.log.model =
    (if d.occ.isNone then pullHistoryOfReports [d.report] else []).map PublicUdpHistoryItem.layerEvent := by
  unfold PublicSourceDrop.log
  rw [PublicUdpLog.model_append, d.leftLog_model, List.nil_append]
  obtain ⟨_, _, _, _ | ⟨_ | _⟩, _ | _⟩ := d <;> rfl

section Draining

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDg (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `c` at the sources and addresses of `now` is `now`. -/
def SameButSources (c now : Cfg) : Prop := { c with s4 := now.s4, s6 := now.s6, addrs := now.addrs } = now

theorem SameButSources.refl (c : Cfg) : SameButSources c c := rfl

theorem SameButSources.fits {c now : Cfg} (same_ : SameButSources c now) {ports boots : List Udp.Host.ReceivePort}
    {req req' : Udp.Host.SendRequest} (fits : Udp.Host.SendFits (sendFactsOf now ports boots req) req') :
    Udp.Host.SendFits (sendFactsOf c ports boots req) req' := by
  rw [← same_] at fits; exact fits

theorem SameButSources.with_sizes {c now : Cfg} (same_ : SameButSources c now) (z4 z6 : Usize) :
    SameButSources { c with z4 := z4, z6 := z6 } { now with z4 := z4, z6 := z6 } := by
  unfold SameButSources at same_ ⊢; rw [← same_]

structure PublicSourceDraining (mem : memory.Memory UM U P Rows Addr) (c₀ c : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (s4 : U32) (s6 : U128) (ad : Addr) (u : UdpState) (l : List RetainedUdpEvent)
    (h : List PublicUdpHistoryItem) (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups) : Prop where
  base : PublicSourceRunKept c₀ facts₀ l h q
  /-- The logged settings differ from the table's own only in sources and addresses. -/
  near : SameButSources c (cfgWithLive c₀ q.live)
  body : PublicSourceBody mem c
    { u with source4 := s4, source6 := s6, addresses := ad, send_error := none } q.res (publicUdpPortHistory h) n
    tagged entries lookups none
  checks : UdpTableChecksTrue mem c u

/-- With no report owed the row native code notes means nothing. -/
theorem PublicSourceBody.with_note {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} (b : PublicSourceBody mem c s q ups n tagged entries lookups none)
    (free : s.send_error = none) (at_ : Usize) :
    PublicSourceBody mem c { s with send_error_at := at_ } q ups n tagged entries lookups none :=
  { b with config := { b.config with send_error := .inl free }, report := b.report }

theorem PublicSourceDraining.drop {mem : memory.Memory UM U P Rows Addr} {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {s4 : U32} {s6 : U128} {ad : Addr}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups} {gone : Usize → Nat} {d : PublicSourceDrop}
    {err : Option fictionet_interface_datagrams.SendRefusal} {at_ : Usize}
    (st : PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u l h q tagged entries lookups)
    (drop : PublicSourceHeadDrop mem n u.rows u'.rows gone entries lookups d)
    (limits : ∀ live limit, d.cause = .size live limit → live.z4 = u.size4_max ∧ live.z6 = u.size6_max)
    (frame : u' = { u with rows := u'.rows, send_error := err, send_error_at := at_ }) :
    ∃ es q' tagged', PublicSourceDraining mem c₀ c facts₀ n s4 s6 ad u' (l ++ es) (h ++ d.log.model) q' tagged'
        (publicSourceLeft entries d.slot) (lookups.set d.slot .none) ∧
      q'.live = q.live ∧ (d.occ.isSome → es = []) := by
  obtain ⟨sock, tx', es, met, pay, read, after, view, view', cause, _⟩ := drop.head
  let s : UdpState := { u with source4 := s4, source6 := s6, addresses := ad, send_error := none }
  have b : PublicSourceBody mem c s q.res (publicUdpPortHistory h) n tagged entries lookups
    none := st.body
  have w : UdpSendRowWritten mem s { s with rows := u'.rows } d.slot sock
      { sock with tx := tx', wait_v6 := .None } :=
    ⟨rfl, drop.count, read, after, drop.other, rfl, rfl, rfl, rfl, rfl⟩
  have checks : UdpTableChecksTrue mem c u' :=
    UdpTableChecksTrue.written (u := s) (u' := { s with rows := u'.rows }) st.checks w
      (show UdpRowChecksTrue _ sock from st.checks _ _ read)
  -- The slot's fields are no part of this state.
  have same_ : ({ ({ s with rows := u'.rows } : UdpState) with send_error_at := at_ } : UdpState) =
      { u' with source4 := s4, source6 := s6, addresses := ad, send_error := none } := by
    rw [frame]
  have noErrors := (b.free rfl).2
  rw [d.log_model, drop.occ]
  cases front : publicSourceAt entries d.slot 0 with
  | true =>
    have some_ : (publicSourceOccAt entries d.slot 0).isSome := (publicSourceOccAt_isSome ..).trans front
    refine ⟨[], q, tagged, ⟨?_, st.near, ?_, checks⟩, rfl, fun _ => rfl⟩ <;>
      rw [show (publicSourceOccAt entries d.slot 0).isNone = false by
        cases eq : publicSourceOccAt entries d.slot 0 with
        | none => rw [eq] at some_; cases some_
        | some _ => rfl]
    · simpa using st.base
    · have left := (b.entry_left drop.inside front w rfl view view').with_note rfl at_
      rw [same_] at left
      simpa using left
  | false =>
    have none_ : publicSourceOccAt entries d.slot 0 = none :=
      Option.not_isSome_iff_eq_none.mp (by rw [publicSourceOccAt_isSome, front]; simp)
    obtain ⟨earlier, packet, later, split, first, status, sent, queued⟩ :=
      b.ordinary_front drop.inside front read view
    have whole := b
    rw [split] at whole
    have left := (whole.ordinary_left drop.inside front first w rfl view view').with_note rfl at_
    rw [same_] at left
    have idle : lookups.set d.slot .none = lookups := ColdWildcardLookups.set_idle (b.ordinary_idle front)
    have pending : (earlier ++ (d.slot, packet) :: later).map Prod.snd = q.res.pending := by
      rw [← b.queueMap, split]
    rw [none_, idle]
    -- The run after the packet left and its report was handed up.
    obtain ⟨events, ran⟩ : ∃ events, PublicSourceRunKept c₀ facts₀ (l ++ events)
        (h ++ (pullHistoryOfReports [d.report]).map PublicUdpHistoryItem.layerEvent)
        (publicSourceRunLeft q (earlier ++ later)) := by
      unfold PublicSourceDrop.report
      cases eq : d.cause with
      | lookup token =>
        rw [eq] at cause
        rw [cause.1] at status
        obtain ⟨_, debt⟩ := status.failed_token
        have out := (st.base.refill b.agrees pending debt noErrors).deliver rfl
          (why := .AddressUnreachable6) rfl (Nat.succ_pos _) d.slot
        rw [publicSourceRunLeft_of_lookup noErrors, List.append_assoc] at out
        exact ⟨_, out⟩
      | size live limit =>
        rw [eq] at cause
        obtain ⟨notFailed, _, unfit, _⟩ := cause
        refine ⟨_, st.base.unfit b.agrees sendFacts pending ?_ fun fits => ?_⟩
        · generalize sock.wait_v6 = wait at status notFailed
          generalize packet.resolution = r at status
          cases status with
          | failed _ => exact (notFailed rfl).elim
          | _ => rfl
        · have yes := (sent.fits_family_iff (UdpRing.layout_bounds view.layout (UdpQueue.run d.entry)
            (List.mem_map.2 ⟨d.entry, List.mem_cons_self, rfl⟩))).mpr (st.near.fits fits)
          rw [← b.config.size4_max, ← b.config.size6_max, ← (limits live limit eq).1, ← (limits live limit eq).2,
            unfit] at yes
          cases Library.ok_inj yes
    refine ⟨events, publicSourceRunLeft q (earlier ++ later), earlier ++ later, ⟨ran, st.near, ?_, checks⟩, rfl,
      fun some_ => by cases some_⟩
    exact left.with_ups (handlePort_report h d.report)

end Draining

end StackGlue.Poll
