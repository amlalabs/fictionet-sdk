import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Host
import TcpLayer.Lemmas.Handshake.SynRecv.ToListen
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Parts
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Cookie.NoRebuilt

/-! # A record's log ends and the next one starts: `RowsInv`, `NotBeforeInv`, `DueInv`

For the step `EndNextStep`: the slot `at_` keeps its record, now LISTEN or
TIME-WAIT with the next log `d`; the ended log (the SYN-RECEIVED log with the
arrival) is a closed log of the record.

* `endNext_rowsInv`: `RowsInv` after the step. The ended log meets
  `closed_inc_ended`: it has ended (`RxAction.toListen`), owes no reply and has
  no ABORT reset pending; its trace facts come with the step. The timed part
  of `closed_inc_ended` (`Recoverable` gives the ACK deadlines) is taken for
  every ended log after the step (`htimed`), as `RelOnTime` proves it.
* `endNext_notBefore`, `endNext_due`: `NotBeforeInv` and `DueInv` after it.
* `endNext_active`: an active slot after the step is the slot with `d`, or
  an untouched slot as it was.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvEndNextHost
open TcpLayerTopHandshakeSynRecvToListen

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {d : Inc Msg}

/-! ## `SlotWf` -/

/-- The row of a slot whose record's last log is `c` matches `c`, when the
row is not CLOSED. -/
theorem slotWf_match {Bf' Rn' : Type} {mem' : memory.Memory M Bf' Rn' Rw Ow}
    {laws' : TcpStorageLaws mem'} {c : Inc Msg} {last : Option (Inc Msg)}
    {l0 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf' Rn'}
    (h : SlotWf deviceMtu laws' config last l0 nm r) (hlast : last = some c) (hne : r.state ≠ .Closed) :
    RowMatchesInc deviceMtu (bufLaw laws') (runsLaw laws') l0 nm r c := by
  unfold SlotWf at h
  have hL := h.listener
  have hF := h.connected
  cases hst : r.state with
  | Closed => exact absurd hst hne
  | Listen =>
    obtain ⟨_, c', hg, hm, _⟩ := hL hst
    rw [hlast] at hg; obtain rfl := Option.some.inj hg; exact hm
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck
  | TimeWait =>
    have hft : HasFourTuple r.state := by rw [hst]; trivial
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      c', hg, hm, _⟩ := hF hft
    rw [hlast] at hg; obtain rfl := Option.some.inj hg; exact hm

/-- `SlotWf` holds against a longer host log when the row's match does. -/
theorem slotWf_mono {Bf' Rn' : Type} {mem' : memory.Memory M Bf' Rn' Rw Ow}
    {laws' : TcpStorageLaws mem'} {last : Option (Inc Msg)}
    {l0 l1 : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf' Rn'}
    (hmono : ∀ c, RowMatchesInc deviceMtu (bufLaw laws') (runsLaw laws') l0 nm r c →
      RowMatchesInc deviceMtu (bufLaw laws') (runsLaw laws') l1 nm r c)
    (h : SlotWf deviceMtu laws' config last l0 nm r) : SlotWf deviceMtu laws' config last l1 nm r := by
  unfold SlotWf at h ⊢
  have hL := h.listener
  have hF := h.connected
  refine { h with
      listener := fun hl => ?_
      connected := fun hf => ?_ }
  · obtain ⟨w, c, hg, hm, hgen⟩ := hL hl
    exact ⟨w, c, hg, hmono c hm, hgen⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, c, hg, hm, hgen⟩ := hF hf
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19,
      b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, c, hg, hmono c hm, hgen⟩

/-- The logs of a record before its last have ended. -/
theorem linked_init_ended :
    ∀ {b : Option (Conn Msg)} {pre : List (Inc Msg)} {c : Inc Msg},
      Linked b ((pre ++ [c]).map Inc.toConn) → ∀ e ∈ pre, ended e.proto = true
  | _, [], _, _, _, he => by cases he
  | b, a :: rest, c, hlk, e, he => by
    simp only [List.cons_append, List.map_cons] at hlk
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at he; subst he
      exact hlk.1.1
    | cons a' rest' =>
      rcases List.mem_cons.mp he with rfl | hr
      · exact hlk.1.1
      · exact linked_init_ended hlk.2 e hr

/-! ## The step's logs -/

theorem endCs_nm (cs0 : Nat → List (Inc Msg)) (nm : Nat) :
    endCs cs0 nm init inc x m d nm = init ++ [endInc inc x m, d] := by
  simp [endCs]

theorem endCs_ne (cs0 : Nat → List (Inc Msg)) {nm n : Nat} (h : n ≠ nm) :
    endCs cs0 nm init inc x m d n = cs0 n := by
  simp [endCs, h]

theorem endInc_proto : (endInc inc x m).proto = inc.proto ++ [.received x] :=
  proto_snoc_rx inc.toConn x m

theorem endNext_ended (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d) :
    ended (endInc inc x m).proto = true := by
  rw [endInc_proto]; exact ended_snoc_toListen inc.proto x H.act

/-- The row after the step matches the next log. -/
theorem endNext_match (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ [endEv (slotRecordId at_ row) inc.pair x m])
      (slotRecordId at_ row) row' d :=
  slotWf_match H.slot_wf rfl H.not_closed

/-- An active slot after the step: the slot `at_` with the next log, or an
untouched slot as it was. -/
theorem endNext_active (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    ∀ i r0 inc0, ActiveRowInc deviceMtu mem laws s' (endCs cs (slotRecordId at_ row) init inc x m d)
        (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) i r0 inc0 →
      (i = at_ ∧ r0 = row' ∧ inc0 = d) ∨ (i ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l i r0 inc0) := by
  intro i r0 inc0 hact_i
  rcases endNext_slot_rel H i r0 hact_i.1 with ⟨rfl, rfl⟩ | ⟨hne_i, hs⟩
  · left
    refine ⟨rfl, rfl, ?_⟩
    have hg := hact_i.2.2.1
    rw [endNext_recId H, endCs_nm] at hg
    simpa using hg.symm
  · right
    have hcs_eq : endCs cs (slotRecordId at_ row) init inc x m d (slotRecordId i r0) =
        cs (slotRecordId i r0) := endCs_ne cs (endNext_other_id_ne H i r0 hne_i)
    have hgl : (cs (slotRecordId i r0)).getLast? = some inc0 := by rw [← hcs_eq]; exact hact_i.2.2.1
    exact ⟨hne_i, hs, hact_i.2.1, hgl,
      slotWf_match (slotWf_of_rowsInv hRows hs) hgl hact_i.2.1⟩

/-- Membership in the record's logs after the step. -/
theorem endNext_mem_cases (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    {nm0 : Nat} {inc0 : Inc Msg}
    (hinc0 : inc0 ∈ endCs cs (slotRecordId at_ row) init inc x m d nm0) :
    (nm0 = slotRecordId at_ row ∧ inc0 = endInc inc x m) ∨
    (nm0 = slotRecordId at_ row ∧ inc0 = d) ∨
    inc0 ∈ cs nm0 ∧ (nm0 = slotRecordId at_ row → inc0 ∈ init) := by
  by_cases heq : nm0 = slotRecordId at_ row
  · subst heq
    rw [endCs_nm] at hinc0
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hinc0
    rcases hinc0 with hp | rfl | rfl
    · exact Or.inr (Or.inr ⟨by rw [H.cs_nm]; exact List.mem_append_left _ hp, fun _ => hp⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [endCs_ne cs heq] at hinc0
    exact Or.inr (Or.inr ⟨hinc0, fun h => absurd h heq⟩)

/-! ## `RowsInv` -/

theorem endNext_reopClean (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      ∀ inc0 ∈ endCs cs (slotRecordId at_ row) init inc x m d nm0,
      ∀ y m0, (inc0.start = .reopened ∧ inc0.carried.getLast? = some (.entry (.received y m0))) →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
  intro nm0 hnm0 inc0 hinc0 y m0 hcar
  have hnm_l := (endNext_names H nm0).mp hnm0
  rcases endNext_mem_cases H hinc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hold, _⟩
  · exact hRows.reopen_no_syn_data _ hnm_l inc (by rw [H.cs_nm]; simp) y m0 hcar
  · exact H.d_clean y m0 hcar
  · exact hRows.reopen_no_syn_data _ hnm_l inc0 hold y m0 hcar

/-- Every log of the records after the step whose next log returns to LISTEN
began with no protocol event (`RowsInv.listen_start_clean`). -/
theorem endNext_listenClean (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) :
    ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      Uniq.AllListenStartClean (endCs cs (slotRecordId at_ row) init inc x m d nm0) := by
  intro nm0 hnm0 inc0 hinc0 hns
  have hnm_l := (endNext_names H nm0).mp hnm0
  rcases endNext_mem_cases H hinc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hold, _⟩
  · exact H.start_clean hns
  · exact absurd (TcpLayerTopHandshakeSynRecvToListen.ended_of_nextStart_listen _ _ hns)
      (by rw [H.d_not_ended]; intro h; cases h)
  · exact hRows.listen_start_clean _ hnm_l inc0 hold hns

/-- The ended log gains the reset that returned the row to LISTEN. -/
theorem endNext_ended_proto (inc : Inc Msg) (x : Rx) (m : RecvMore) :
    (endInc inc x m).proto = inc.proto ++ [.received x] := by
  change proj (entries (inc.carried ++ (inc.own ++ [.entry (.received x m)]))) = _
  rw [← List.append_assoc, TcpProtoSpec.HostCalls.Uniq.entries_append,
    TcpProtoSpec.HostCalls.Uniq.proj_append]
  rfl

/-- The next log starts in LISTEN with no protocol event. -/
theorem endNext_next_proto (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d) :
    d.proto = [] := by
  have next : ∀ before, nextStart (endInc inc x m).toConn before = .listen := by
    intro before
    unfold nextStart
    rw [show (endInc inc x m).toConn.proto = _ from endNext_ended_proto inc x m, List.getLast?_concat]
    exact ite_eq_left H.act
  obtain ⟨_, starts, carried⟩ := H.follows
  have empty : proj (entries d.carried) = [] := by
    rcases starts with same | ⟨_, fresh⟩
    · rw [next] at same
      rw [same] at carried
      rw [show d.carried = listenCarried _ _ from carried,
        TcpProtoSpec.HostCalls.Uniq.proj_listenCarried]
      exact H.start_clean (next none)
    · rw [fresh] at carried
      rw [show d.carried = [] from carried]
      rfl
  change proj (entries (d.carried ++ d.own)) = []
  rw [H.d_own, List.append_nil]
  exact empty

theorem endNext_rowsInv (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (htimed : ∀ nm0 ∈ names (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m])),
      ∀ inc0 ∈ endCs cs (slotRecordId at_ row) init inc x m d nm0, ended inc0.proto = true →
      ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable
          (l ++ [endEv (slotRecordId at_ row) inc.pair x m])
          ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest
            (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) →
        AckDeadlinesOkCalls (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) nm0
          inc0.agreed inc0.proto ∧
        FinishedAckOkCalls (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) nm0
          inc0.agreed inc0.proto)) :
    RowsInv mem laws config key cookieKey deviceMtu s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  set nm := slotRecordId at_ row with hnm_def
  set l' := l ++ [endEv nm inc.pair x m]
  set cs2 := endCs cs nm init inc x m d
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hft : HasFourTuple row.state := by rw [H.syn_recv]; trivial
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have hrec' : slotRecordId at_ row' = nm := endNext_recId H
  have hmatch' := endNext_match H
  have hend1 := endNext_ended H
  have howns_d : ActiveRowOwns deviceMtu mem laws s' l' nm d :=
    ⟨at_, row', endNext_slot_at H, H.not_closed, hrec', hmatch'⟩
  have hother := endNext_other_id_ne H
  have hslot_cs : ∀ i r0, i ≠ at_ → cs2 (slotRecordId i r0) = cs (slotRecordId i r0) :=
    fun i r0 hi => endCs_ne cs (hother i r0 hi)
  let suffix : List (HostEv Msg) := [.conn nm ⟨some inc.pair, none, .entry (.received x m)⟩]
  have logAppend : toHostLog l' = toHostLog l ++ suffix := endNext_toHostLog nm inc.pair
  have ordinary : ∀ n tag time, HostEv.conn n tag ∈ suffix →
      tag.ev ≠ .entry (.wire (.closed time .handOff)) := by
    intro n tag time member closes
    simp only [suffix, List.mem_singleton, HostEv.conn.injEq] at member
    rw [member.2] at closes
    cases closes
  have complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l') :=
    logAppend.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe hRows.handOffs_complete ordinary
  have oldLength := TcpLayerTopRecoverable.subLog_length_last hR H.match0.in_names H.cs_nm
  have currentFrame i n :
      (current (cs2 n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
      (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    by_cases selected : n = nm
    · subst n
      change (current (endCs cs nm init inc x m d nm) _).map _ = _
      rw [endCs_nm, H.cs_nm]
      exact TcpLayerTopTimersTickReturnReads.current_key_endIncWith_old init inc d [] (.received x m)
        (subLog nm ((toHostLog l).take i)).length (by
          rw [← oldLength]
          exact TcpLayerTopRecoverable.subLog_take_length_le _ _ _)
    · change (current (endCs cs nm init inc x m d n) _).map _ = _
      rw [endCs_ne cs selected]
  have recipient : ∀ i r c, ActiveRowInc deviceMtu mem laws s' cs2 l' i r c →
      r.reopen.from_tw = true → hostHandedOff (toHostLog l') cs2 (slotRecordId i r) c = true := by
    intro i r c active fromTw
    rcases endNext_active H hRows i r c active with ⟨sameSlot, sameRow, sameInc⟩ | ⟨other, old⟩
    · subst i; subst r; subst c
      rw [H.from_tw] at fromTw
      cases fromTw
    · have same := hslot_cs i r other
      have last : (cs (slotRecordId i r)).getLast? = some c := by
        obtain ⟨_, _, read, _⟩ := old
        exact read
      rw [logAppend, hostHandedOff_append_same same
        (fun j donor close time _ atTag closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hRows.handOffs_complete ordinary
            j donor close time atTag closes)
        (fun j n _ _ _ _ _ => TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame j n))
        (fun j _ n _ => congrArg (·.listening) (TcpLayerTopRecoverable.stateOf_congr _ (currentFrame j n)))
        c (same.symm ▸ List.mem_of_getLast? last)]
      exact hRows.handoff_recipient i r c old fromTw
  have floor : HandoffIsnFloor deviceMtu mem laws s' cs2 l' := by
    refine TcpLayerTopRecoverable.handoffIsnFloor_append hRows.handoff_isn_floor hRows.handOffs_complete
      logAppend ordinary currentFrame ?_
    intro i r c active k bound chosen
    rcases endNext_active H hRows i r c active with ⟨sameSlot, sameRow, sameInc⟩ | ⟨other, old⟩
    · subst i; subst r; subst c
      rw [hrec', oldLength] at bound
      change k < TcpLayerTopHandshakeHostLog.totalOwn init + inc.own.length at bound
      have prefixBound : k < TcpLayerTopHandshakeHostLog.totalOwn (init ++ [endInc inc x m]) := by
        rw [TcpLayerTopHandshakeHostLog.totalOwn_append, TcpLayerTopHandshakeHostLog.totalOwn_cons,
          TcpLayerTopHandshakeHostLog.totalOwn_nil]
        simp only [endInc, List.length_append, List.length_singleton]
        omega
      rw [hrec'] at chosen
      change incAt (endCs cs nm init inc x m d nm) k = some d at chosen
      rw [endCs_nm, show init ++ [endInc inc x m, d] = (init ++ [endInc inc x m]) ++ [d] by
        simp, TcpLayerTopHandshakeHostLog.incAt_append_left _ _ prefixBound] at chosen
      have present := incAt_mem _ _ _ chosen
      have ended : ended d.proto = true := by
        rcases List.mem_append.mp present with earlier | last
        · have linked := (hR.1 nm H.match0.in_names).2.1
          rw [H.cs_nm] at linked
          exact Uniq.ended_of_mem_init_linked init inc linked d earlier
        · rw [List.mem_singleton.mp last]
          exact hend1
      exact (Bool.false_ne_true (H.d_not_ended.symm.trans ended)).elim
    · rw [hslot_cs i r other] at chosen
      exact ⟨i, r, c, old, rfl, rfl, id, chosen⟩
  refine hRows.keep (gen := H.host_generation) (complete := complete) (recipient := recipient)
    (floor := floor)
    (paws := hRows.paws_used.step (fun n named c member => by
      have old := (endNext_names H _).mp named
      rcases endNext_mem_cases H member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨prior, _⟩
      · exact Or.inl ⟨_, old, inc, by rw [H.cs_nm]; simp, rfl⟩
      · exact Or.inl ⟨_, old, inc, by rw [H.cs_nm]; simp, H.d_agreed⟩
      · exact Or.inl ⟨_, old, c, prior, rfl⟩))
    (sends := hRows.sends_covered.step (fun n named c member => by
      have old := (endNext_names H _).mp named
      rcases endNext_mem_cases H member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨prior, _⟩
      · refine Or.inr ?_
        rw [endNext_ended_proto]
        exact (hRows.sends_covered.of_last old H.cs_nm).append_quiet (es := [.received x])
      · refine Or.inr ?_
        rw [endNext_next_proto H]
        exact TcpProtoSpec.HostCalls.SendsCover.nil
      · exact Or.inl ⟨_, old, c, prior, rfl, rfl⟩))
    (firsts := hRows.first_values.step (fun n named c member => by
      have old := (endNext_names H _).mp named
      rcases endNext_mem_cases H member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨prior, _⟩
      · refine Or.inr ?_
        rw [endNext_ended_proto]
        exact (hRows.first_values.of_last old H.cs_nm).grow fun none_ =>
          (peerSyn_passed (.inr (by rw [H.act]; nofun))).trans none_
      · refine Or.inr ?_
        rw [endNext_next_proto H]
        exact .nil
      · exact Or.inl ⟨_, old, c, prior, rfl, rfl⟩))
    (fun _ hnm => (endNext_names H _).mp hnm)
    { count_ok := ?_, rows := ?_,
      reopen_no_syn_data := endNext_reopClean H hRows, listen_start_clean := ?_,
      all_syns_ws := ?_, slot_wf := ?_,
      closed_inc_ended := ?_, unique_tcb := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n, hc, hle⟩ := hRows.count_ok; exact ⟨n, by rw [H.count]; exact hc, hle⟩
  · intro i r0 hs'
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact
        { cold_mask_sound := by
              exact H.cold
          live_no_reset := fun hne0 => by
              rw [H.reset]; exact hlive_rst
          live_no_close_report := fun hne0 => by
              rw [H.reports_kept.1]; exact hRows.live_no_close_report i row H.slot hne_cl
          est_fin_none := fun established => by
              exact False.elim (H.not_established established)
          est_recv_fin := fun established => by
              exact False.elim (H.not_established established)
          closed_fin_none := fun closed => absurd closed H.not_closed
          iss_lt := H.iss_lt
          rx_shift_eq := by
              rw [H.rx_storage]; exact hRows.rx_shift_eq i row H.slot
          retrans_limits_wf := by
              exact H.retrans_wf
          next_rtt_default := by
              exact H.next_rtt_default
          syn_una_iss_sync := fun hft0 => by
              exact H.syn_una_iss hft0
          ts_offset_sync := fun hft0 => by
              exact H.ts_offset hft0
          receive_shift_sync := fun hft0 => by
              exact H.receive_shift hft0
          pre_sync_clean := by
              exact H.pre_sync
          send_max_le_buf := fun hft0 => by
              exact H.send_max_le_buf hft0 }
    · exact hRows.rows i r0 hs
  · -- listen_start_clean
    intro nm0 hnm0 inc0 hinc0 hns
    exact endNext_listenClean H hRows nm0 hnm0 inc0 hinc0 hns
  · -- all_syns_ws
    intro nm0 hnm0 inc0 hinc0 hcr
    have hnm_l := (endNext_names H nm0).mp hnm0
    rcases endNext_mem_cases H hinc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hold, _⟩
    · exact H.inc1_syns_ws hcr
    · exact H.d_syns_ws hcr
    · exact hRows.all_syns_ws _ hnm_l inc0 hold hcr
  · -- slot_wf
    intro i r0 hs'
    rcases endNext_slot_rel H i r0 hs' with ⟨hi, hr⟩ | ⟨hne_i, hs⟩
    · rw [hi, hr]
      show SlotWf deviceMtu laws config (cs2 (slotRecordId at_ row')).getLast? l' (slotRecordId at_ row') row'
      rw [hrec']
      have hg : (cs2 nm).getLast? = some d := by
        show (endCs cs nm init inc x m d nm).getLast? = some d
        rw [endCs_nm]; simp
      rw [hg]
      exact H.slot_wf
    · show SlotWf deviceMtu laws config (cs2 (slotRecordId i r0)).getLast? l' (slotRecordId i r0) r0
      rw [hslot_cs i r0 hne_i]
      exact slotWf_mono (fun c hm => endNext_matchOther H i r0 c hne_i hm) (slotWf_of_rowsInv hRows hs)
  · -- closed_inc_ended
    intro nm0 hnm0 inc0 hinc0 hno
    have hnm_l := (endNext_names H nm0).mp hnm0
    rcases endNext_mem_cases H hinc0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hold, hinit⟩
    · obtain ⟨net, hnet, _, _⟩ := H.inc1_ok
      refine TcpLayerTopTimersTickLogParts.ClosedIncOk.of_ended hend1 hnet ?_ ?_ (by exact_flag H.inc1_pending)
        (htimed _ hnm0 _ hinc0 hend1)
      · rw [endInc_proto]; exact owedReplies_snoc_toListen inc.agreed inc.proto x H.act
      · rw [endInc_proto]; exact pendingAbort_snoc_received inc.agreed inc.proto x
    · exact absurd howns_d hno
    · have hno_l : ¬ ActiveRowOwns deviceMtu mem laws s l nm0 inc0 := by
        rintro ⟨i, r0, hs, hne0, hnm_i, hm0⟩
        by_cases hi : i = at_
        · subst hi
          have hr_eq := endNext_slot_old_eq H hs; subst hr_eq
          have hp := hinit hnm_i.symm
          have hlk := (hR.1 _ hnm_l).2.1
          rw [← hnm_i, H.cs_nm] at hlk
          have hend_t := linked_init_ended hlk inc0 hp
          rw [hm0.not_ended] at hend_t; cases hend_t
        · exact hno ⟨i, r0, ((endNext_slot_fwd H i r0 hs).resolve_left (fun h0 => hi h0.1)).2,
            hne0, hnm_i, by rw [← hnm_i]; exact endNext_matchOther H i r0 inc0 hi (hnm_i ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hRows.closed_inc_ended nm0 hnm_l inc0 hold hno_l
      exact ⟨hend, hunt, htimed _ hnm0 _ hinc0 hend⟩
  · -- unique_tcb
    intro i j r1 r2 hne_ij hs1 hs2 hf1 hf2
    rcases endNext_slot_rel H i r1 hs1 with ⟨rfl, rfl⟩ | ⟨hi, h1⟩
    · rcases endNext_slot_rel H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · exact absurd rfl hne_ij
      · rw [H.ends_eq hf1]; exact hRows.unique_tcb i j row r2 hne_ij H.slot h2 hft hf2
    · rcases endNext_slot_rel H j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
      · rw [H.ends_eq hf2]; exact hRows.unique_tcb i j r1 row hne_ij h1 H.slot hf1 hft
      · exact hRows.unique_tcb i j r1 r2 hne_ij h1 h2 hf1 hf2
  · -- reopen_saved_sync
    intro i r0 inc0 hact_i hftw
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨hne_i, hact0⟩
    · rw [H.from_tw] at hftw; cases hftw
    · exact hRows.reopen_saved_sync i r0 inc0 hact0 hftw

/-! ## `NotBeforeInv` -/

theorem endNext_notBefore (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hNB : NotBeforeInv deviceMtu mem laws s cs l) :
    NotBeforeInv deviceMtu mem laws s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  refine
    { rto_floor := ?_, persist_floor := ?_, persist_at_una := ?_, time_wait_exact := ?_,
      time_wait_only := ?_, user_timeout_valid := ?_, idle_positive_and_eligible := ?_,
      idle_deadlines_exact := ?_,
      rtt_min_floor := ?_, timers_wake_eq := ?_ }
  · intro i r0 inc0 hact_i hrt
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.rto_floor hrt
    · exact hNB.rto_floor i r0 inc0 hact0 hrt
  · intro i r0 inc0 hact_i hpe
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.persist_floor hpe
    · exact hNB.persist_floor i r0 inc0 hact0 hpe
  · intro i r0 inc0 hact_i hpe
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact Or.inl (H.persist_at_una hpe)
    · have clock : s.clock.val ≤ s'.clock.val := by rw [H.clk]; omega
      exact (hNB.persist_at_una i r0 inc0 hact0).clock_mono clock hpe
  · intro i r0 inc0 hact_i htw
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.time_wait_exact htw
    · exact hNB.time_wait_exact i r0 inc0 hact0 htw
  · intro i r0 hs' hne_tw
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.time_wait_only hne_tw
    · exact hNB.time_wait_only i r0 hs hne_tw
  · intro i r0 hs' hut
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.user_timeout_valid hut
    · exact hNB.user_timeout_valid i r0 hs hut
  · intro i r0 hs' hid
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.idle_positive hid
    · exact hNB.idle_positive_and_eligible i r0 hs hid
  · intro i r0 hs'
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.idle_exact
    · exact hNB.idle_deadlines_exact i r0 hs
  · intro i r0 hs'
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · rw [H.rtt_config]; exact hNB.rtt_min_floor i row H.slot
    · exact hNB.rtt_min_floor i r0 hs
  · intro i r0 hs'
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact H.wake_eq
    · exact hNB.timers_wake_eq i r0 hs

/-! ## `DueInv` -/

theorem endNext_due (H : EndNextStep mem laws config key cookieKey deviceMtu s s' cs l now at_ row row' init inc x m d)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hDue : DueInv deviceMtu mem laws s cs l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
      (endCs cs (slotRecordId at_ row) init inc x m d) (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]))
    (notBefore : NotBeforeInv deviceMtu mem laws s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m])) :
    DueInv deviceMtu mem laws s' (endCs cs (slotRecordId at_ row) init inc x m d)
      (l ++ [endEv (slotRecordId at_ row) inc.pair x m]) := by
  have hne_cl : row.state ≠ .Closed := by rw [H.syn_recv]; intro h; cases h
  have hlive_rst : row.reset = .None := hRows.live_no_reset at_ row H.slot hne_cl
  have hclk_le : s.clock.val ≤ s'.clock.val := by rw [H.clk]; omega
  have hsub : ∀ e ∈ l, e ∈ l ++ [endEv (slotRecordId at_ row) inc.pair x m] :=
    fun _ h => List.mem_append_left _ h
  refine
    { owed_conn_replies := ?_, active_open_syn_due := ?_, ack_deadline_armed := ?_,
      unacked_rto_armed := ?_, unacked_retransmit_armed := ?_, zwp_armed := ?_, window_waits := ?_,
      fin_queued_progress := ?_, fin_queued_ready := ?_, text_kept := ?_, resend_kept := ?_,
      unsent_progress := ?_, pending_reset_tracked := ?_, pending_report_pullable := ?_ }
  · intro i r0 inc0 hact_i how
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact Or.inl (H.owed_ready how)
    · exact owedHeld_mono (hDue.owed_conn_replies i r0 inc0 hact0 how) hclk_le
  · intro i r0 inc0 hact_i hss
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact absurd hss H.not_syn_sent
    · exact fun hnx => (hDue.active_open_syn_due i r0 inc0 hact0 hss hnx).imp id
        (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by omega)⟩)
  · intro i r0 inc0 idx rx hact_i hidx hneeds hno_ack
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · have h := H.ack_armed idx rx hidx hneeds hno_ack
      rw [endNext_recId H]; exact h
    · obtain ⟨h1, h2, h3, hdisj⟩ := hDue.ack_deadline_armed i r0 inc0 idx rx hact0 hidx hneeds hno_ack
      refine ⟨h1, h2, h3, ?_⟩
      rcases hdisj with h1' | ⟨ha, hdef, hdb | hle_c⟩ | h3'
      · exact Or.inl h1'
      · obtain ⟨t_def, hmem, hle, hlt⟩ := hdb
        exact Or.inr (Or.inl ⟨ha, hdef, Or.inl ⟨t_def, hsub _ hmem, hle, hlt⟩⟩)
      · exact Or.inr (Or.inl ⟨ha, hdef, Or.inr (Nat.le_trans hle_c hclk_le)⟩)
      · exact Or.inr (Or.inr h3')
  · intro i r0 inc0 t0 hact_i heo
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · obtain ⟨hlt, progress⟩ := H.rto_armed t0 heo
      exact ⟨hlt, progress.imp id (Or.imp id Or.inl)⟩
    · obtain ⟨hlt, progress⟩ := hDue.unacked_rto_armed i r0 inc0 t0 hact0 heo
      exact ⟨hlt, progress.imp id (Or.imp id (fun bound => bound.clock_mono hclk_le))⟩
  · intro i r0 inc0 hact_i hlt
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · rcases H.next_state with hl | htw
      · exact Or.inr (Or.inr hl)
      · have heq := hact_i.2.2.2.tw_una_max htw
        rw [heq] at hlt
        exact absurd hlt (Nat.lt_irrefl _)
    · exact (hDue.unacked_retransmit_armed i r0 inc0 hact0 hlt).imp_right
        (fun h => h.imp_left (fun bound => bound.clock_mono hclk_le))
  · intro i r0 inc0 b0 hact_i hpw hbuf
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · obtain ⟨equal, ahead⟩ := H.zwp_armed b0 hpw hbuf
      exact ⟨fun h => (equal h).imp id (Or.imp id (Or.imp id Or.inl)),
        fun h => (ahead h).imp id (Or.imp id Or.inl)⟩
    · obtain ⟨equal, ahead⟩ := hDue.zwp_armed i r0 inc0 b0 hact0 hpw hbuf
      have carry (bound : RtoProgressClock r0 s.clock) : RtoProgressClock r0 s'.clock :=
        bound.clock_mono hclk_le
      exact ⟨fun h => (equal h).imp id (Or.imp id (Or.imp id carry)),
        fun h => (ahead h).imp id (Or.imp id carry)⟩
  · intro i r0 inc0 hact_i
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · rcases H.next_state with listens | over
      · exact .of_opening hact_i.2.2.2 (.inl listens)
      · have four : HasFourTuple r0.state := by rw [over]; trivial
        exact .of_timeWait hact_i.2.2.2 four (rows.connected hact_i.1 four) over
          (TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore hact_i over).2.2.1
    · exact hDue.window_waits i r0 inc0 hact0
  · intro i r0 inc0 hact_i hfin
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.fin_progress hfin
    · rcases hDue.fin_queued_progress i r0 inc0 hact0 hfin with a | b | c | e
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
  · intro i r0 inc0 hact_i hfin huna hbuf hfree
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact .inl (H.fin_ready hfin huna hbuf)
    · exact hDue.fin_queued_ready i r0 inc0 hact0 hfin huna hbuf hfree
  · intro i r0 inc0 hact_i
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.text_ready
    · exact hDue.text_kept i r0 inc0 hact0
  · intro i r0 inc0 hact_i
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.resend_ready
    · exact (hDue.resend_kept i r0 inc0 hact0).mono hclk_le
  · intro i r0 inc0 hact_i hft_i hne_ss hpos heq
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact H.unsent_progress hft_i hpos heq
    · rcases hDue.unsent_progress i r0 inc0 hact0 hft_i hne_ss hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by omega))
  · intro i r0 hs' hrst
    rcases endNext_slot_rel H i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact absurd (H.reset.trans hlive_rst) hrst
    · exact hDue.pending_reset_tracked i r0 hs hrst
  · intro i r0 inc0 hact_i hnp
    rcases endNext_active H hRows i r0 inc0 hact_i with ⟨rfl, rfl, rfl⟩ | ⟨_, hact0⟩
    · exact absurd (endNext_match H).no_pending_obl hnp
    · obtain ⟨h1, h2⟩ := hDue.pending_report_pullable i r0 inc0 hact0 hnp
      exact ⟨h1, by rw [H.reports_owed]; exact h2⟩

end TcpLayerTopHandshakeSynRecvEndNextRows
