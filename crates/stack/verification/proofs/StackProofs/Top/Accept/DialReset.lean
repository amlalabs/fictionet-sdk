import StackProofs.Top.Accept.DialInPoll
import StackProofs.Top.Accept.FrameToIp
import StackProofs.Top.Accept.NotHanded
import StackProofs.Top.Accept.PolledRecords
import TcpLayer.Top.Calls.ResetCloses

/-! # The reset that comes first since a dial, in a poll

`StandsWith.reset_polled`: after a poll whose first frame resets a dial that no frame came for before, TCP's record has
the end of the dial's connection. No SYN came inside the host before IP took the frame (`ResetCame.none_inside`), so TCP heard none
for the dial (`StandsWith.no_syn_heard`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec.HostCalls (tcpNameId toHostLog_append)
open TcpLayerTopJoin (project)
open TcpTop (Heard)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile} {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {step : Step} {d : Dial}

/-- The segment has the SYN bit. -/
private abbrev HasSyn (octets : TcpProtoSpec.Bytes) : Prop := (TcpProtoSpec.parseHeader octets).flags.syn = true

/-- No SYN of the other end came inside the host in the part of the poll before it takes its first frame. -/
theorem ResetCame.none_inside {mid : PublicModel p} {part rest : List (PublicObservation p)} {at_ : p.State}
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
    (came : ResetCame s g step (r.and (recordsSeen (part ++ rest) items)) d)
    (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m next (part ++ rest))
    (ordered : call.Ordered m next (part ++ rest) entries calls) (reached : PublicReached p after next) (ran : RunStepOf call step)
    (there : PublicReached p at_ mid) (through : m.Follows part mid)
    (none_ : (Machines.Calls.arrivals (PublicObservation.links part)).length = 0) :
    Outside s { r with ipLog := mid.ipLog } d HasSyn := by
  rintro ⟨e, inside, now, ev, taken, f, packet, rfl, since, down, bytes, back, syn⟩
  obtain ⟨ip, -, -, _, _, _, frame, _, -, read, fits, resets, alone⟩ := came
  have bare : m.base.medium = .Ip := stands.holds.medium ▸ ip
  have follows := ordered.valid.follows
  have rise := (stands.ip_times_after saw follows reached ran.shown).rise
  rw [ipRules_code, stands.holds.ip, stands.records.ipLog, ← follows.ipLog, ← follows.base] at rise
  obtain ⟨took, among, rfl⟩ := first_taken ordered reached bare stands.settings.limit ran none_ read
    (fits.trans (Nat.min_le_left ..))
  obtain ⟨cast, onRecord⟩ := packet_taken there reached through follows bare rise among resets.1.2.2.1 resets.1.2.2.2.2.2.2.2.1
  obtain ⟨early, late, split⟩ := List.append_of_mem inside
  change mid.ipLog = _ at split
  rw [HasSyn, (header_reads _).2.2.2.1] at syn
  refine alone ⟨early, _, late ++ PublicObservation.ipSteps rest, cast, ?_,
    ⟨now, ev, taken, f, packet, rfl, since, down, bytes, back, ?_⟩, ?_⟩
  · change r.ipLog ++ PublicObservation.ipSteps (part ++ rest) = _
    rw [stands.records.ipLog, PublicObservation.ipSteps_append, ← List.append_assoc, ← through.ipLog, split]
    simp
  · simpa [TcpProtoSpec.Flags.ofNat, Nat.testBit_eq_decide_div_mod_eq] using syn
  · rw [stands.holds.ip, List.flatMap_append]
    exact List.mem_append_right _ onRecord

/-- So TCP heard no SYN for the dial. -/
theorem StandsWith.no_syn_heard {mid : PublicModel p} {part : List (PublicObservation p)} {at_ : p.State}
    (stands : StandsWith codeOffsets s n before m g r) (saw : call.Saw m next seen) (follows : m.Follows seen next)
    (reached : PublicReached p after next) (shown : StepOf call step) (dialled : d ∈ g.dials) (none_ : g.got.drop d.got = [])
    (there : PublicReached p at_ mid) (within : part ⊆ seen) (through : m.Follows part mid)
    (few : (Machines.Calls.arrivals (PublicObservation.links part)).length ≤ 0)
    (outside : Outside s { r with ipLog := mid.ipLog } d HasSyn) :
    ∀ x ∈ TcpProtoSpec.HostForm.subLog (tcpNameId d.nm) (TcpProtoSpec.HostCalls.toHostLog (project mid.tcpLog)),
      ∀ got more, x.ev = .entry (.received got more) → got.seg.isSyn = false := by
  intro x inside got more is
  have old := stands.heard d dialled (K := HasSyn) (outside.mono (by
    rw [stands.records.ipLog]; exact through.ipLog ▸ List.subset_append_left ..))
  rw [recordOf, stands.records.tcpLog] at old
  have none_ := List.drop_eq_nil_iff.mp none_
  obtain ⟨_, _, _, _, opened⟩ := stands.syns.opened dialled
  have new := (heard_le_frames (K := HasSyn) stands.reached there through (pair := d.toFlow.pair) (by
    rw [through.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append]
    exact List.mem_append_left _ (stands.records.tcpLog ▸ opened)) (stands.syns.not_handed stands.opens (stands.holds.follows follows reached)
      stands.reached reached saw follows shown dialled ((stands.dated d dialled).trans
        (StackAcceptJoin.clocked_of_stands stands.standsAt call shown).after) within there through rfl outside)).trans few
  have quiet : (TcpProtoSpec.HostForm.subLog (tcpNameId d.nm) (TcpProtoSpec.HostCalls.toHostLog (project mid.tcpLog))).countP
      (Heard ·.ev HasSyn) = 0 := by
    rw [through.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append, TcpProtoSpec.HostCalls.Uniq.subLog_append,
        List.countP_append]
    omega
  have no : ¬ Heard x.ev HasSyn := by simpa using List.countP_eq_zero.mp quiet x inside
  rw [is] at no
  rw [TcpProtoSpec.Segment.isSyn, TcpTop.received_header there.tcp.1 inside is]
  exact Bool.not_eq_true _ ▸ no

/-- **After a poll whose first frame resets a dial**, for which none came before, the connection of the dial is over. -/
theorem StandsWith.reset_polled (stands : StandsWith codeOffsets s n before m g r)
    (finished : FinishesPoll (shownBy call)) (saw : call.Saw m next seen)
    {entries : List (PublicDeviceEntry p.D)} {calls : List (PublicDeviceCall p.D)}
        (ordered : call.Ordered m next seen entries calls)
    (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (dialled : d ∈ g.dials) (came : ResetCame s g step (r.and (recordsSeen seen items)) d) :
    ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) d.nm fun _ log => OverAs .reset log := by
  have ⟨ip, takes, none_, _, _, _, _, _, went, brought, fits, resets, _⟩ := came
  have on := stands.dial_logged dialled went
  have valid := ordered.valid
  obtain ⟨frames, _, _, is, run⟩ := frames_read stands.reached valid ran finished (by rw [brought]; nofun)
  obtain ⟨frame, _, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp (is.symm.trans brought)
  cases run with | frame here synced delivered rest =>
  obtain ⟨_, x, found, brought, bytes⟩ :=
    stands.brought finished ran dialled went takes (stands.hands_bare ip fits resets.1.2.2.1 here) List.prefix_rfl resets.1
      resets.2.1 here synced delivered
  obtain ⟨rst, ack, noSyn, acks⟩ := reset_header resets
  rw [← bytes] at rst ack noSyn acks
  obtain ⟨part, ⟨_, rfl⟩, through, few⟩ := here.follows
  have outside := came.none_inside stands saw ordered reached ran here.reached through (Nat.le_zero.mp few)
  have closed := TcpTop.reset_closes found.rel
    (found.dial_on (through.tcpLog ▸ on.step (.of_holders here.rows.holders) (Nat.le_refl _)))
    (stands.no_syn_heard saw valid.follows reached ran.shown dialled none_ here.reached (List.subset_append_left ..) through few
      outside) brought rst ack noSyn acks
  refine connectionNow_of_log ((TcpTop.unheld_connectionLog (tcpRel_of_reached reached (stands.records.step valid read)
    (stands.holds.follows valid.follows reached)) (named_after rfl (stands.records.tcpLog ▸ on.named))
    ((stands.name_since finished.setsTcpClock (stands.dials.each d dialled).nm rest.moved).closed closed)).mono fun _ _ => Or.inl)

end StackAccept
