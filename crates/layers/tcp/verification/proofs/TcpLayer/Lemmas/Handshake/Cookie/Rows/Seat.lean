import TcpLayer.Lemmas.Handshake.Cookie.Rows.Syns
import TcpLayer.Lemmas.Handshake.Cookie.Rows.Names
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Due
import TcpLayer.Lemmas.Handshake.Cookie.Inv.Events
import TcpLayer.Lemmas.Handshake.Cookie.Host2.Congr
import TcpLayer.Lemmas.Handshake.Cookie.Host.Frame
import TcpLayer.Lemmas.Handshake.Specs.ListenerTakes
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Close.Arrive.Rfc.HostReadsHandoffDonor
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Inv.TopInv.RowsInvKeep
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Frame.Host

/-!
# `RowsInv` after a seated cookie confirmation

RFC 4987 §3.6: one `takeGeneral` on host `s` (record logs `cs`, call log
`l`) seats a cookie connection on the LISTEN row `row` in slot `at_` (record
`nm`) and takes its confirming <ACK> `y`. The host `s2` it leaves holds the
final ESTABLISHED row `c'` in slot `at_`, every other slot as it was, the
same row count and host generation; the call log grows by the rebuilt <SYN>
`r`, the rebuilt <SYN,ACK> `sx`, the <ACK> (`openEvs`) and the <ACK>'s
reactions `rest`; record `nm`'s last log becomes the cookie open's
`openInc` (`seatedLogs`, as part b2's `hostReads_cookie_seat` reads it).

`seated_rowsInv` concludes `RowsInv` of `s2` at those logs. The final row's
own clauses (`RowClauses`, `slot_wf` with its `RowMatchesInc`, and
`from_tw_clear`) come from its `ProcRowOk` (`hok`); the record clauses of the
opened log from its protocol log `[r, sx, y]` (`Rows/Syns`); every other slot
and record by the frame. The clauses the step changes:

* `unique_tcb`: the final row's ends are the pair `p` (`RowMatchesInc.pair_eq`)
  and the lookup that named the listener found no TCB of `p`
  (`ListenerTakes`);
* `closed_inc_ended`: the opened log is owned by `c'`; the listener's log is
  the opened log's predecessor, so it was owned before only by the listener;
* `handoff_recipient`, `handoff_isn_floor`: `c'` is not from TIME-WAIT, the
  events close no hand-off, and record `nm`'s reading of every prefix of the
  old log is the listener's (`recordAt_opened_pre`).

Native check (`cookie_seat_fact.rs`, release,
`P5_RUNS=500000`): 351,255 seated confirmations; in each the take named a
LISTEN row, the row count and host generation are kept, the seated row keeps
the listener's generation, is not from TIME-WAIT (and its reopen state is the
empty one), its ends are the pair, no row held a TCB of the pair before, and
the ends of the four-tuple rows after are distinct.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow TcpLayerTopDataHostBurst
open TcpLayerCookieShape TcpLayerCookieTrace
open TcpLayerTopHandshakeHostLog (totalOwn incAt_append_left current_append_left mem_names_take
  mem_names_of_getElem?_conn)
open TcpLayerTopHandshakeListenSynTrace (ListenClean entry_before_last_listen)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerCookieRows

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **`RowsInv` after a seated cookie confirmation.** See the module comment. -/
theorem seat_rowsInv
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s2 : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {init : List (Inc Msg)} {inc : Inc Msg} {at_ : Usize} {row c' : conn.Conn Bf Rn}
    {srcA dstA : fictionet_core.addresses.Address} {net0 : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {p : Pair Address} {tag : Cookie.Tag} {net : Network} {a : Agreed}
    {peerMss localMss : Nat}
    {r : Rx} {rm : RecvMore} {sx : Tx} {sm : SendMore} {y : Rx} {ym : RecvMore}
    {es : List (Entry Msg)} {rest : List (CallsEv Msg)}
    -- The host before the take.
    (hreads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (hrows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    -- The row in LISTEN that takes the <ACK>, and the pair the lookup named.
    (hslot : SlotSome mem s at_ row) (hlis : row.state = .Listen)
    (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hclean : ListenClean l (slotRecordId at_ row) row.bound inc)
    (htakes : TcpLayerTopHandshakeSpecs.ListenerTakes mem s row net0 sp dp)
    (hnet_of : network_of srcA dstA = ok (some net0))
    (hp : p = ⟨⟨tcpToAddr dstA, UInt16.ofNat dp.val⟩, ⟨tcpToAddr srcA, UInt16.ofNat sp.val⟩⟩)
    -- The <ACK> confirms a cookie; the rebuilt segments are the ones it determines.
    {irs : UInt32} (confirms : Cookie.confirms tag net y.t y.seg = some (peerMss, irs))
    (synSeg : r.seg = Cookie.rebuiltSyn net y.seg irs peerMss)
    (synAckSeg : sx.seg = Cookie.rebuiltSynAck net y.seg irs localMss)
    (synAt : r.t = y.t) (synAckAt : sx.t = y.t)
    (synTaken : r.d.action = .process) (values : FirstOf a r.seg)
    (hproto' : (openInc inc p a r rm sx sm y ym es).proto = [.received r, .sent sx, .received y])
    (hrest : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) y.t e)
    -- The host's reading of the new log (part b2) and the clock after (part c).
    (hreads' : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym es]))
      (tcpCookieTags cookieKey))
    (hclk' : ClockInv mem laws config key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)))
    -- The host the take leaves.
    (hs2_cnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows)
    (hs2_at : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows at_ = ok (some c'))
    (hs2_ne : ∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j)
    (hs2_gen : s2.generation = s.generation)
    -- The final row.
    (hr'_gen : c'.generation = row.generation) (hft' : HasFourTuple c'.state)
    (hns' : c'.state ≠ .SynSent)
    (hok : ProcRowOk mem laws (config.places (slotRecordId at_ row)) (TcpLayerTopStart.placesOf laws row) key cookieKey deviceMtu s2
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)) at_ c'
      (openInc inc p a r rm sx sm y ym es)) :
    RowsInv mem laws config key cookieKey deviceMtu s2
      (TcpLayerCookieHost2.seatedLogs cs (toHostLog l) (slotRecordId at_ row)
        (init ++ [openInc inc p a r rm sx sm y ym es]))
      (l ++ (openEvs (slotRecordId at_ row) p r rm sx sm y ym ++ rest)) := by
  set nm := slotRecordId at_ row with hnm
  set inc' := openInc inc p a r rm sx sm y ym es with hinc'
  set evs := openEvs nm p r rm sx sm y ym ++ rest with hevs
  set cs' := TcpLayerCookieHost2.seatedLogs cs (toHostLog l) nm (init ++ [inc']) with hcs'def
  have sh : Shape r sx y := shape_of confirms synSeg synAckSeg synTaken
  -- The listener's record before the take.
  have hrm_old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc := by
    obtain ⟨-, inc0, hlast0, hrm0, -⟩ := (hrows.slot_wf at_ row hslot).listener hlis
    rw [hcs, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      Option.some.injEq] at hlast0
    subst hlast0
    exact hrm0
  have hrec_nm := hreads.1 nm hrm_old.in_names
  rw [hcs] at hrec_nm
  have hlinked := hrec_nm.2.1
  have hflat : (subLog nm (toHostLog l)).map Tagged.ev = ((init ++ [inc]).map fun c => c.own).flatten :=
    hrec_nm.ownEvents
  have htot : (subLog nm (toHostLog l)).length = totalOwn (init ++ [inc]) := by
    have hlen := congrArg List.length hflat
    simpa [totalOwn] using hlen
  have hent := hclean.2.2.1
  -- The events: every host event is a quiet event of `nm`; none closes a hand-off.
  have hquiet : ∀ h0 ∈ toHostLog evs, QuietOf nm y.t h0 :=
    TcpLayerCookieInv.quiet_open synAt synAckAt hrest
  have hthl : toHostLog (l ++ evs) = toHostLog l ++ toHostLog evs := toHostLog_append l evs
  have hnames' : ∀ n, n ∈ names (toHostLog (l ++ evs)) ↔ n ∈ names (toHostLog l) :=
    names_seated hrm_old.in_names synAt synAckAt hrest
  have noHandoff : ∀ n x t, HostEv.conn n x ∈ toHostLog evs →
      x.ev ≠ .entry (.wire (.closed t .handOff)) := by
    intro n x t member closes
    rw [hevs, TcpLayerCookieInv.toHostLog_open] at member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with (same | same) | burst
    · obtain ⟨-, rfl⟩ := HostEv.conn.inj same; cases closes
    · obtain ⟨-, rfl⟩ := HostEv.conn.inj same; cases closes
    · rw [show (procEv nm p y ym :: rest) = [procEv nm p y ym] ++ rest from rfl, toHostLog_append,
        List.mem_append] at burst
      rcases burst with receive | internal
      · simp only [procEv, toHostLog, List.mem_singleton, HostEv.conn.injEq] at receive
        rw [receive.2] at closes
        cases closes
      · exact TcpLayerTopDataHostBurst.internalConnEvs_no_handoff hrest n x t internal closes
  -- The record logs after the take.
  have hcs'_nm : cs' nm = init ++ [inc'] := by simp [cs', TcpLayerCookieHost2.seatedLogs]
  have hcs'_other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n := fun n hn hin => by
    simp [cs', TcpLayerCookieHost2.seatedLogs, hn, hin]
  have agree : ∀ n ∈ names (toHostLog (l ++ evs)),
      cs' n = Function.update cs nm (init ++ [inc']) n :=
    seatedLogs_agree_seated cs _ hrm_old.in_names synAt synAckAt hrest
  -- The slots after the take.
  have hslot2_at : SlotSome mem s2 at_ c' := TcpLayerCookieInv.slot_at hslot hs2_cnt hs2_at
  have hrid : slotRecordId at_ c' = nm := TcpLayerCookieInv.recordId_eq hr'_gen
  have hother_ne : ∀ j (rj : conn.Conn Bf Rn), j ≠ at_ → slotRecordId j rj ≠ nm :=
    fun j rj hj => TcpLayerCookieInv.other_id_ne (row := row) j rj hj
  have hmatch' : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) nm c' inc' := by
    rw [← hrid]; exact (hok.slot_wf.connected hft').matched.1
  have hgl' : (cs' (slotRecordId at_ c')).getLast? = some inc' := by rw [hrid, hcs'_nm]; simp
  have hact : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s2 cs' (l ++ evs) j rj c0 →
      (j = at_ ∧ rj = c' ∧ c0 = inc') ∨ (j ≠ at_ ∧ ActiveRowInc deviceMtu mem laws s cs l j rj c0) :=
    fun j rj c0 active => TcpLayerCookieInv.active_back hrows rfl hs2_cnt hs2_ne hs2_at hr'_gen j rj c0
      (TcpLayerCookieHost2.activeRowInc_congr agree active)
  -- Another row's match against the grown log.
  have hmatch_other : ∀ i r0 inc0, i ≠ at_ →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc0 →
      RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) (l ++ evs) (slotRecordId i r0) r0 inc0 := by
    intro i r0 inc0 hne_i hm0
    have hne_n : slotRecordId i r0 ≠ nm := hother_ne i r0 hne_i
    exact { hm0 with
      in_names := (hnames' _).mpr hm0.in_names
      listen_sync := fun hlis0 => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm0.listen_sync hlis0
        refine ⟨h1, h2, h3, ?_, h5, ?_⟩
        · rw [hthl, awaitsAt_append_quiet hquiet]; exact h4
        · rw [hthl, TcpLayerTopRecoverable.subLog_append, subLog_of_quiet_ne hquiet hne_n,
            List.append_nil]
          exact h6
      passive_binding_sync := by
        rw [hthl, awaitsAt_append_quiet hquiet]; exact hm0.passive_binding_sync
      syn_recv_listen_carried := fun received passive => by
        have carried := hm0.syn_recv_listen_carried received passive
        rw [hthl, awaitsAt_append_quiet hquiet]
        exact carried }
  -- The record clauses.
  have hproto' : inc'.proto = [.received r, .sent sx, .received y] := hproto'
  have reopenNoSynData : ∀ n ∈ names (toHostLog (l ++ evs)), ∀ c0 ∈ cs' n,
      ∀ y0 m0, (c0.start = .reopened ∧ c0.carried.getLast? = some (.entry (.received y0 m0))) →
        y0.d.queued = [] ∧ y0.seg.header.flags.fin = false := by
    intro n hn c0 hc0 y0 m0 hcar
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.reopen_no_syn_data _ hn_l c0 (by rw [hcs]; exact List.mem_append_left _ h1) y0 m0 hcar
      · exact hrows.reopen_no_syn_data _ hn_l inc (by rw [hcs]; simp) y0 m0 hcar
    · rw [hcs'_other n hnn hn_l] at hc0
      exact hrows.reopen_no_syn_data n hn_l c0 hc0 y0 m0 hcar
  have listenStartClean : ∀ n ∈ names (toHostLog (l ++ evs)), ∀ c0 ∈ cs' n,
      nextStart c0.toConn = .listen → proj (entries (startPrefix c0.agreed c0.log)) = [] := by
    intro n hn c0 hc0 next
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.listen_start_clean _ hn_l c0 (by rw [hcs]; exact List.mem_append_left _ h1) next
      · exact absurd next (TcpLayerTopFrameHostRows.nextStart_ne_listen _ hmatch'.not_ended)
    · rw [hcs'_other n hnn hn_l] at hc0
      exact hrows.listen_start_clean n hn_l c0 hc0 next
  have allSynsWs : ∀ n ∈ names (toHostLog (l ++ evs)), ∀ c0 ∈ cs' n,
      crossingSyns c0.proto = false →
      ∀ s1 ∈ ourSyns c0.proto, ∀ s2 ∈ ourSyns c0.proto, s1.wsValues.isEmpty = s2.wsValues.isEmpty := by
    intro n hn c0 hc0 hcr
    have hn_l := (hnames' n).mp hn
    by_cases hnn : n = nm
    · subst hnn
      rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
      rcases hc0 with h1 | rfl
      · exact hrows.all_syns_ws _ hn_l c0 (by rw [hcs]; exact List.mem_append_left _ h1) hcr
      · rw [hproto']; exact syns_ws_rsy sh
    · rw [hcs'_other n hnn hn_l] at hc0
      exact hrows.all_syns_ws n hn_l c0 hc0 hcr
  -- The hand-off frames: record `nm`'s reading of the old log is the listener's.
  have currentFrame : ∀ i n (tag0 : Tagged Msg) t, (toHostLog l)[i]? = some (.conn n tag0) →
      tag0.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key =
        (current (cs n) (subLog n ((toHostLog l).take i)).length).map TcpLayerTopRecoverable.key := by
    intro i n tag0 t atClose closes
    by_cases same : n = nm
    · subst same
      have before := entry_before_last_listen hflat hent atClose closes id
      rw [hcs'_nm, hcs, current_append_left init [inc'] before, current_append_left init [inc] before]
    · rw [hcs'_other n same (mem_names_of_getElem?_conn atClose)]
  have recordFrame : ∀ i n, n ∈ names ((toHostLog l).take i) →
      recordAt cs' ((toHostLog l).take i) n = recordAt cs ((toHostLog l).take i) n := by
    intro i n named
    by_cases same : n = nm
    · subst same
      have hopened : inc' = TcpLayerCookieHost.opened inc p a
          ([Ev.rebuilt (Entry.received r rm), Ev.rebuilt (Entry.sent sx sm)] ++
            (Entry.received y ym :: es).map Ev.entry) := by
        simp [hinc', openInc, TcpLayerCookieHost.opened]
      have frame := TcpLayerCookieHost.recordAt_opened_pre (cs := cs)
        (cs' := Function.update cs nm (init ++ [inc'])) (log := toHostLog l) hcs
        (by rw [Function.update_self, hopened]) (fun n hn => Function.update_of_ne hn _ _) hclean.1 hent
        htot i nm
      rw [TcpProtoSpec.HostForm.recordAt_eq] at frame ⊢
      rw [TcpProtoSpec.HostForm.recordAt_eq, Function.update_self] at frame
      rw [hcs'_nm]
      exact frame
    · rw [TcpProtoSpec.HostForm.recordAt_eq, TcpProtoSpec.HostForm.recordAt_eq,
        hcs'_other n same (mem_names_take named)]
  have handoffRecipient : ∀ j rj c0, ActiveRowInc deviceMtu mem laws s2 cs' (l ++ evs) j rj c0 →
      rj.reopen.from_tw = true → hostHandedOff (toHostLog (l ++ evs)) cs' (slotRecordId j rj) c0 = true := by
    intro j rj c0 active reopened
    rcases hact j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨hja, old⟩
    · rw [hok.from_tw_clear] at reopened
      cases reopened
    · have same := hcs'_other _ (hother_ne j rj hja) old.in_names
      rw [hthl, hostHandedOff_append_same same
        (fun i donor close t _ atClose closes _ =>
          TcpLayerTopFrameToListen.handOffRecipient_in_prefix hrows.handOffs_complete noHandoff
            i donor close t atClose closes)
        (fun i n tag0 t _ atClose closes =>
          TcpLayerTopRecoverable.handoffRead_eq_of_current_key (currentFrame i n tag0 t atClose closes))
        (fun i _ n named => congrArg (·.listening) (recordFrame i n named))
        c0 (same.symm ▸ List.mem_of_getLast? old.latest)]
      exact hrows.handoff_recipient j rj c0 old reopened
  have handoffFloor : HandoffIsnFloor deviceMtu mem laws s2 cs' (l ++ evs) := by
    refine TcpLayerTopRecoverable.handoffIsnFloor_append_cases hrows.handoff_isn_floor
      hrows.handOffs_complete hthl currentFrame ?_ ?_
    · intro j rj c0 active i donor close t _ atClose closes paired chosen _
      rcases hact j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨hja, old⟩
      · rw [hrid] at paired chosen
        have earlier := TcpLayerTopCloseArriveHandoff.handoff_prior_listener_index
          hreads hrm_old.in_names hcs hent atClose closes paired
        rw [hcs'_nm, incAt_append_left init [inc'] earlier] at chosen
        exact (Bool.false_ne_true (active.matched.not_ended.symm.trans
          (Uniq.ended_of_mem_init_linked init inc hlinked _ (incAt_mem _ _ _ chosen)))).elim
      · rw [hcs'_other _ (hother_ne j rj hja) old.in_names] at chosen
        exact ⟨j, rj, c0, old, rfl, rfl, id, chosen⟩
    · intro i fresh donor close t _ _ _ _ _ atClose closes
      rw [hthl, List.getElem?_append_right fresh] at atClose
      exact (noHandoff donor close t (List.mem_of_getElem? atClose) closes).elim
  refine hrows.keep (gen := hs2_gen)
    (complete := hthl.symm ▸ TcpLayerTopFrameToListen.handOffsComplete_append_safe
      hrows.handOffs_complete noHandoff)
    (recipient := handoffRecipient) (floor := handoffFloor)
    (kept := (hrows.timers_kept.of_listen hcs hcs'_nm
      (TcpLayerTopRecoverable.subLog_length_last hreads hrm_old.in_names hcs) hclean.1 rfl (List.append_assoc ..)
      hcs'_other).append (TcpLayerCookieInv.open_keeps_none hrest))
    (paws := hrows.paws_used.last_used (fun n => (hnames' n).mp) hcs hcs'_nm hcs'_other (hok.paws hft' hns'))
    (sends := hrows.sends_covered.last (fun n => (hnames' n).mp) hcs hcs'_nm hcs'_other fun _ => by
      rw [hproto']; exact TcpProtoSpec.HostCalls.SendsCover.of_opening synTaken)
    (firsts := hrows.first_values.last (fun n => (hnames' n).mp) hcs hcs'_nm hcs'_other fun _ => by
      rw [hproto']
      exact (TakesFirst.of_arrival (p := []) (more := []) rfl values).grow fun none_ =>
        absurd none_ (by
          rw [peerSyn_taken rfl (by rw [synSeg]; rfl) synTaken]; nofun))
    (fun _ hn => (hnames' _).mp hn)
    { count_ok := ?_, rows := ?_, reopen_no_syn_data := reopenNoSynData,
      listen_start_clean := listenStartClean, all_syns_ws := allSynsWs, slot_wf := ?_,
      closed_inc_ended := ?_,
      ungiven_places := hrows.ungiven_places.of_slot hslot hok.places
        (fun j r hs => (TcpLayerCookieInv.slot_back hs2_cnt hs2_ne hs2_at j r hs).imp_left (.imp .symm .symm)),
      unique_tcb := ?_, reopen_saved_sync := ?_ }
  · obtain ⟨n0, h1, h2⟩ := hrows.count_ok
    exact ⟨n0, hs2_cnt.trans h1, h2⟩
  · intro j rj hsj
    rcases TcpLayerCookieInv.slot_back hs2_cnt hs2_ne hs2_at j rj hsj with ⟨rfl, rfl⟩ | ⟨_, hs⟩
    · exact (congrArg config.places hrid).symm ▸ hok.toRowClauses
    · exact hrows.rows j rj hs
  · intro j rj hsj
    rcases TcpLayerCookieInv.slot_back hs2_cnt hs2_ne hs2_at j rj hsj with ⟨rfl, rfl⟩ | ⟨hja, hs⟩
    · exact TcpLayerTopFrameRows.RowSlotWfWith.map_matched ((congrArg config.places hrid).symm ▸ hok.slot_wf)
        (fun ⟨hm, hg⟩ => ⟨inc', hgl', hm, hg⟩)
    · exact TcpLayerTopFrameRows.RowSlotWfWith.map_matched (hrows.slot_wf j rj hs) (fun ⟨c0, hgl, hm, hg⟩ =>
        ⟨c0, by rw [hcs'_other _ (hother_ne j rj hja) hm.in_names]; exact hgl,
          hmatch_other j rj c0 hja hm, hg⟩)
  · intro n hn c0 hc0 hnot
    have hn_l := (hnames' n).mp hn
    have hc_old : c0 ∈ cs n := by
      by_cases hnn : n = nm
      · subst hnn
        rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with h1 | rfl
        · rw [hcs]; exact List.mem_append_left _ h1
        · exact absurd ⟨at_, c', hslot2_at, (by intro h0; rw [h0] at hft'; exact hft'), hrid, hmatch'⟩ hnot
      · rw [hcs'_other n hnn hn_l] at hc0; exact hc0
    have hnot_old : ¬ ActiveRowOwns deviceMtu mem laws s l n c0 := by
      rintro ⟨j, rj, hsj, hne_cl, hid, hrmj⟩
      rcases TcpLayerCookieInv.slot_fwd hslot hs2_cnt hs2_ne j rj hsj with ⟨rfl, rfl⟩ | ⟨hja, hs2j⟩
      · -- The listener owned `c0` before: it is the listener's last log `inc`, not `inc'`.
        have hn_eq : n = nm := hid.symm
        subst hn_eq
        rw [hcs'_nm, List.mem_append, List.mem_singleton] at hc0
        rcases hc0 with h1 | rfl
        · exact Bool.false_ne_true (hrmj.not_ended.symm.trans
            (Uniq.ended_of_mem_init_linked init inc hlinked c0 h1))
        · rw [hcs, List.mem_append, List.mem_singleton] at hc_old
          rcases hc_old with h1 | same
          · exact Bool.false_ne_true (hrmj.not_ended.symm.trans
              (Uniq.ended_of_mem_init_linked init inc hlinked _ h1))
          · have hlen := congrArg (fun x : Inc Msg => x.own.length) same
            simp [hinc', openInc] at hlen
      · exact hnot ⟨j, rj, hs2j, hne_cl, hid, hid ▸ hmatch_other j rj c0 hja (hid.symm ▸ hrmj)⟩
    obtain ⟨ended, endpointTrace, -⟩ := hrows.closed_inc_ended n hn_l c0 hc_old hnot_old
    exact ⟨ended, endpointTrace,
      TcpLayerTopDataRelOnTime.closed_inc_ended_timed_of_rowsInv hclk' hreads' reopenNoSynData
        listenStartClean hn hc0 ended⟩
  · intro i j r1 r2 hij hs1 hs2 hf1 hf2
    have apart : ∀ k (rk : conn.Conn Bf Rn), k ≠ at_ → SlotSome mem s k rk → HasFourTuple rk.state →
        rk.ends ≠ c'.ends := by
      intro k rk _ hsk hfk same
      apply htakes.2 k rk hsk
      rw [TcpLayerTopHandshakeArriveDispatch.matchesPeerConn_iff_endsToPair rk srcA dstA net0 sp dp hnet_of]
      refine ⟨hfk, ?_⟩
      rw [same, hmatch'.pair_eq hft', ← hp]
      rfl
    rcases TcpLayerCookieInv.slot_back hs2_cnt hs2_ne hs2_at i r1 hs1 with ⟨rfl, rfl⟩ | ⟨hi, hs1'⟩ <;>
      rcases TcpLayerCookieInv.slot_back hs2_cnt hs2_ne hs2_at j r2 hs2 with ⟨rfl, rfl⟩ | ⟨hj, hs2'⟩
    · exact absurd rfl hij
    · exact fun same => apart j r2 hj hs2' hf2 same.symm
    · exact apart i r1 hi hs1' hf1
    · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hf1 hf2
  · intro j rj c0 active reopened
    rcases hact j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨_, old⟩
    · rw [hok.from_tw_clear] at reopened
      cases reopened
    · exact hrows.reopen_saved_sync j rj c0 old reopened

#print axioms seat_rowsInv

end TcpLayerCookieRows
