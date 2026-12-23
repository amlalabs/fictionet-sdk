import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrain
import StackProofs.Top.Glue.PollPublicPollJoinSocketsLeaves
import StackProofs.Top.Glue.PollPublicPollJoinSocketsRan
import StackProofs.Top.Glue.PollNetTraceUdpEnds

/-! # One datagram taken off its row by the slow sync, with the queue it leaves -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- `PublicSourceDraining.drop` with the ordinary queue it leaves. -/
theorem PublicSourceDraining.drop_tags {mem : memory.Memory UM U P Rows Addr} {c₀ c : Cfg} {facts₀ : Udp.Host.Facts}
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
      q'.live = q.live ∧ PublicSourceFrontLeft entries tagged d.slot tagged' ∧ ∀ e ∈ es, UdpReportEvent e := by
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
    refine ⟨[], q, tagged, ⟨?_, st.near, ?_, checks⟩, rfl, .inl (by
      obtain ⟨e, here, row, first⟩ := publicSourceAt_iff.mp front
      exact ⟨e, here, row, first, rfl⟩), (fun _ no => nomatch no)⟩ <;>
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
    obtain ⟨events, ran, reports⟩ : ∃ events, PublicSourceRunKept c₀ facts₀ (l ++ events)
        (h ++ (pullHistoryOfReports [d.report]).map PublicUdpHistoryItem.layerEvent)
        (publicSourceRunLeft q (earlier ++ later)) ∧ ∀ e ∈ events, UdpReportEvent e := by
      unfold PublicSourceDrop.report
      cases eq : d.cause with
      | lookup token =>
        rw [eq] at cause
        rw [cause.1] at status
        obtain ⟨_, debt⟩ := status.failed_token
        have out := (st.base.refill b.agrees pending debt noErrors).deliver rfl
          (why := .AddressUnreachable6) rfl (Nat.succ_pos _) d.slot
        rw [publicSourceRunLeft_of_lookup noErrors, List.append_assoc] at out
        exact ⟨_, out, List.forall_mem_cons.mpr ⟨.refill, List.forall_mem_cons.mpr ⟨.pull, List.forall_mem_singleton.mpr (.handUp _)⟩⟩⟩
      | size live limit =>
        rw [eq] at cause
        obtain ⟨notFailed, _, unfit, _⟩ := cause
        refine ⟨_, st.base.unfit b.agrees sendFacts pending ?_ fun fits => ?_, List.forall_mem_cons.mpr ⟨.pull, List.forall_mem_singleton.mpr (.unfit ..)⟩⟩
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
      .inr ⟨front, earlier, packet, later, split, rfl⟩, reports⟩
    exact left.with_ups (handlePort_report h d.report)

/-- What its pull's report says of it. -/
def PublicSourceDrop.finish (d : PublicSourceDrop) : UdpFinish :=
  match d.cause with
  | .lookup _ => .result d.slot .AddressUnreachable6
  | .size _ _ => .refused .DoesNotFit

/-- The taken entry passes one report up, and nothing to IP. -/
theorem PublicSourceHeadDrop.crossing {mem : memory.Memory UM U P Rows Addr} {n : Usize} {rows rows' : Rows}
    {gone : Usize → Nat} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {d : PublicSourceDrop}
    (drop : PublicSourceHeadDrop mem n rows rows' gone entries lookups d) :
    ∃ items, PublicUdpCrossing d.log items ∧ (∀ e ∈ items, EvAboveOnly e) ∧ d.log.sends = [] ∧
      items.filterMap PublicUdpHistoryItem.finish = [d.finish] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, cause, _⟩ := drop.head
  obtain ⟨slot, pos, entry, occ, reason⟩ := d
  cases occ with
  | none =>
    refine ⟨_, .layer .nil (pullHistoryOfReports [PublicSourceDrop.report ⟨slot, pos, entry, none, reason⟩])
      (by simp [pullHistoryOfReports]),
      fun e here => ?_, publicLayerLog_sends _, by cases reason <;> rfl⟩
    rcases List.mem_cons.mp here with rfl | here
    · trivial
    · rcases List.mem_singleton.mp here with rfl; trivial
  | some occ =>
    cases reason with
    | size live limit =>
      refine ⟨[.up (.record (.Sent (.Refused .DoesNotFit)))], ?_, fun e here => ?_, by cases occ <;> rfl, rfl⟩
      · cases occ with
        | wildcard occ =>
          exact .passedUp (log := []) (event := .wildcard (.syncDropUnfit occ pos live)) rfl .nil
        | named occ => exact .passedUp (log := []) (event := .named (.unfit occ pos)) rfl .nil
        | bootstrap occ => exact .passedUp (log := []) (event := .bootstrap (.unfit occ pos)) rfl .nil
      · rcases List.mem_singleton.mp here with rfl; trivial
    | lookup token =>
      obtain ⟨hop, rfl, _⟩ := cause.2.2
      refine ⟨[.up (.record (.IpResult (some slot) (.Refused .AddressUnreachable6)))], ?_, fun e here => ?_,
        by cases occ <;> rfl, rfl⟩
      · have row : occ.slot = slot := by
          obtain ⟨e, _, at_, _, eq⟩ := publicSourceOccAt_some drop.occ.symm
          rw [← eq]; exact at_
        cases occ with
        | wildcard occ =>
          exact .passedUp (event := .wildcard (.drainUnsentRefusal occ .AddressUnreachable6 _)) rfl
            (.expired (log := []) (event := .wildcard (.unsentRefusal occ .AddressUnreachable6)) (hop := hop) rfl .nil)
        | named occ =>
          rw [← row]
          exact .passedUp (event := .named (.report occ .AddressUnreachable6)) rfl
            (.expired (log := []) (event := .named (.unsent occ .AddressUnreachable6)) (hop := hop) rfl .nil)
        | bootstrap occ =>
          rw [← row]
          exact .passedUp (event := .bootstrap (.report occ .AddressUnreachable6)) rfl
            (.expired (log := []) (event := .bootstrap (.unsent occ .AddressUnreachable6)) (hop := hop) rfl .nil)
      · rcases List.mem_singleton.mp here with rfl; trivial

#print axioms PublicSourceDraining.drop_tags
#print axioms PublicSourceHeadDrop.crossing

end StackGlue.Poll
